-- Prove2me | Theorems.hex_84.hex_3c.Thm_AdvFaultPCP_lemma_2_21
-- name    : AdvFaultPCP.lemma_2_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:48.472712+00:00
-- url     : https://prove2.me/theorems/843c0dfb-c223-5f7c-a8b9-b8b8eee8a16b
-- title:
--   Lemma 2.21: fault detection and mending against additive faults imply them against all faults
-- statement:
--   Let $\mathcal R$ be a circuit over $\mathbb F_q$ using space $N$, $\mathcal E_{run},\mathcal E_{det}$ families of bad sets, $D_{in},D_{out}$ decorated codes and $\bar{\mathcal O}$ a set of functions. (1) If $(\mathcal R,\mathcal E_{run},D_{in},D_{out},\mathcal E_{det})$ satisfies Definition 2.18 (Items 1 and 2) when only additive $\mathcal E_{run}$-avoiding faults are considered, it is a fault-detecting gadget for $\bar{\mathcal O}$. (2) If it satisfies the mending property for additive $\mathcal E_{run}$-avoiding faults, it satisfies it for all $\mathcal E_{run}$-avoiding faults.
--
--   Differences from the source:
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 2.21, p. 19

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 2.21 (arXiv:2608.16860v1, p. 19). If the data `(R, ℰ_run, D_in, D_out, ℰ_det)` and
`Ō` satisfy Definition 2.18 when only additive `ℰ_run`-avoiding faults are considered, then they
satisfy it for all `ℰ_run`-avoiding faults: (1) fault detection against additive faults implies
fault detection; (2) the mending property against additive faults implies the mending property. -/
theorem lemma_2_21 {F N ιin ιout Min Mout : Type*} [Field F] [Fintype F] [Fintype N]
    (R : Circuit F N) (ein : ιin → N) (eout : ιout → N) (Erun Edet : Set (Finset (N × ℕ)))
    (Din : DCode F ιin Min) (Dout : DCode F ιout Mout) (O : Set (Min → Mout)) :
    (IsFDGadgetP R.IsAdditive R ein eout Erun Din Dout Edet O →
      IsFDGadget R ein eout Erun Din Dout Edet O) ∧
    (IsMendingP R.IsAdditive R ein eout Erun Dout Edet O →
      IsMending R ein eout Erun Dout Edet O) := by sorry

end AdvFaultPCP
