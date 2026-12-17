-- Prove2me | Theorems.hex_6b.hex_07.Thm_AdvFaultPCP_lemma_2_24
-- name    : AdvFaultPCP.lemma_2_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:04.747497+00:00
-- url     : https://prove2.me/theorems/6b07995c-f0ef-5bcb-b5f2-ea9b6fe8ca79
-- title:
--   Lemma 2.24: parallel composition of fault-detecting gadgets (corrected: Ō¹ ⊔ Ō², R¹ ⊔ R²)
-- statement:
--   For $i\in[2]$ let $(\mathcal R^i,\mathcal E^i_{run},D^i_{in},D^i_{out},\mathcal E^i_{det})$ be a fault-detecting gadget for $\bar{\mathcal O}^i$ using space $N_i$ and the same time $T$. Then $(\mathcal R^1\sqcup\mathcal R^2,\mathcal E^1_{run}\sqcup\mathcal E^2_{run},D^1_{in}\sqcup D^2_{in},D^1_{out}\sqcup D^2_{out},\mathcal E^1_{det}\sqcup\mathcal E^2_{det})$ is a fault-detecting gadget for $\bar{\mathcal O}^1\sqcup\bar{\mathcal O}^2=\{(x_1,x_2)\mapsto(O_1(x_1),O_2(x_2))\}$ using space $N_1\sqcup N_2$ and time $T$. If both gadgets are mending, so is the parallel composition.
--
--   Differences from the source:
--   - correction: Equation (2): R = R² ⊔ R¹ and Ō = Ō¹ ⊔ Ō¹ → R¹ ⊔ R² and Ō¹ ⊔ Ō²; reason: typo: the lemma defines R¹ ⊔ R² just above and the proof (p. 22) uses (R¹[F¹](y₁), R²[F²](y₂)) and Ō¹ ⊔ Ō²
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 2.24, p. 22

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 2.24 (parallel composition; arXiv:2608.16860v1, p. 22). Let
`(R^i, ℰ^i_run, D^i_in, D^i_out, ℰ^i_det)` be a fault-detecting gadget for `Ō^i` using space
`N_i` and the same time `T`, `i = 1, 2`. Then
`(R¹ ⊔ R², ℰ¹_run ⊔ ℰ²_run, D¹_in ⊔ D²_in, D¹_out ⊔ D²_out, ℰ¹_det ⊔ ℰ²_det)` is a
fault-detecting gadget for `Ō¹ ⊔ Ō² = {(x₁, x₂) ↦ (O₁(x₁), O₂(x₂))}` using space `N₁ ⊔ N₂` and
time `T`; if both gadgets are mending, so is the parallel composition. -/
theorem lemma_2_24 {F N1 N2 ι1 ι2 κ1 κ2 A1 A2 B1 B2 : Type*} [Field F] [Fintype F]
    [Fintype N1] [Fintype N2]
    (R1 : Circuit F N1) (R2 : Circuit F N2) (hT : R1.T = R2.T)
    (ein1 : ι1 → N1) (eout1 : κ1 → N1) (ein2 : ι2 → N2) (eout2 : κ2 → N2)
    (E1run E1det : Set (Finset (N1 × ℕ))) (E2run E2det : Set (Finset (N2 × ℕ)))
    (D1in : DCode F ι1 A1) (D1out : DCode F κ1 B1) (D2in : DCode F ι2 A2) (D2out : DCode F κ2 B2)
    (O1 : Set (A1 → B1)) (O2 : Set (A2 → B2))
    (h1 : IsFDGadget R1 ein1 eout1 E1run D1in D1out E1det O1)
    (h2 : IsFDGadget R2 ein2 eout2 E2run D2in D2out E2det O2) :
    IsFDGadget (Circuit.parComp R1 R2) (Sum.map ein1 ein2) (Sum.map eout1 eout2)
        (inlFam E1run ∪ inrFam E2run) (D1in.sum D2in) (D1out.sum D2out)
        (inlFam E1det ∪ inrFam E2det)
        {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = fun x : A1 × A2 => (o1 x.1, o2 x.2)} ∧
      (IsMending R1 ein1 eout1 E1run D1out E1det O1 →
        IsMending R2 ein2 eout2 E2run D2out E2det O2 →
        IsMending (Circuit.parComp R1 R2) (Sum.map ein1 ein2) (Sum.map eout1 eout2)
          (inlFam E1run ∪ inrFam E2run) (D1out.sum D2out) (inlFam E1det ∪ inrFam E2det)
          {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = fun x : A1 × A2 => (o1 x.1, o2 x.2)}) := by sorry

end AdvFaultPCP
