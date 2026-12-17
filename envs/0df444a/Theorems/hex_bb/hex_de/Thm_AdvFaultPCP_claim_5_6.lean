-- Prove2me | Theorems.hex_bb.hex_de.Thm_AdvFaultPCP_claim_5_6
-- name    : AdvFaultPCP.claim_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:30.854287+00:00
-- url     : https://prove2.me/theorems/bbde6a7d-57d0-5b31-904c-c320c54d679b
-- title:
--   Claim 5.6: the composition of (48) and (49) is a mending subfield fault-detecting gadget for R̄ in time O((T̄ + log r)u⁴n²(log n)²)
-- statement:
--   Let $C_T$ be the constant of the time bounds of Theorem 4.1. Suppose (48) is a mending fault-detecting gadget (Definition 5.4) for the identity on $\mathbb F_r^{K_{in}}$ and (49) $(\tilde{\mathcal R}^2,\tilde{\mathcal E}^2_{run},\tilde D_{in},\tilde D_{out},\tilde{\mathcal E}^2_{det})$ a fault-detecting gadget (Definition 5.4) for $\bar{\mathcal R}(\cdot):\mathbb F_r^{K_{in}}\to\mathbb F_r^{K_{out}}$, both on $q$-ary dits $\tilde N$, $|\tilde N|\le3(u+1)n^u$, the output dits of the first being the input dits of the second, with times $\tilde T^1+2\le C_T\cdot16\log r\cdot u^4n^2(\log n)^2+2$ and $\tilde T^2\le C_T\max(\bar T,1)u^4n^2(\log n)^2$, $u\ge1$, $n\ge2$. Then the sequential composition (50) $(\tilde{\mathcal R}=\tilde{\mathcal R}^2\circ(\tilde{\mathcal R}^1)',\tilde{\mathcal E}^2_{run}\sqcup(\tilde{\mathcal E}^1)_{run},\tilde D_{in},\tilde D_{out},\tilde{\mathcal E}^2_{det}\sqcup(\tilde{\mathcal E}^1)'_{det})$ is a mending fault-detecting gadget for $\bar{\mathcal R}(\cdot)$ using space $\tilde N$ and time $\tilde T^1+2+\tilde T^2\le C((\bar T+\log r)u^4n^2(\log n)^2)$, with $C$ depending only on $C_T$.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: time ≤ O((T̄ + log r) u⁴n²(log n)²) → ∃ C > 0 (depending only on C_T) with the bound C (T̄ + log₂ r) u⁴ n² (log₂ n)²; reason: an O(·) inside a proof; u ≥ 1 and n ≥ 2 hold in the proof (u ≥ 4, n large), and at n = 1 the right side is 0
--   - encoding: space max{|Ñ¹|, |Ñ²|} ≤ 3(u+1)n^u → both gadgets on one finite dit type Ñ with |Ñ| ≤ 3(u+1)n^u; reason: the composition acts on the common set of dits, as in Lemma 2.22
--   - encoding: families of bad sets E subset 2^{N^{sqcup T}} → families of finite subsets of N x N with the hypothesis WithinTimes (all times in 1..T); reason: the paper types the families by the circuit's own timesteps; no instance changes
--   - encoding: log → Real.logb 2; reason: logarithms are base 2 (Section 5.2, p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 5.6 (proof of Theorem 5.1), p. 59

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 5.6 (proof of Theorem 5.1, Item 1; arXiv:2608.16860v1, p. 59), stated over the objects
of the proof. Let `C_T` be the constant of the time bounds of Theorem 4.1. Suppose (48)
`((R̃¹)', Ẽ¹_run, D̃_in, D̃_in, (Ẽ¹)'_det)` is a mending fault-detecting gadget in the sense of
Definition 5.4 for the identity on `F_r^{K_in}`, and (49) `(R̃², Ẽ²_run, D̃_in, D̃_out, Ẽ²_det)` is
a fault-detecting gadget in the sense of Definition 5.4 for `R̄(·) : F_r^{K_in} → F_r^{K_out}`,
both on `q`-ary dits `Ñ` with `|Ñ| ≤ 3(u+1)n^u` (`D̃_α = (C(q,u,n,k,K_α), Enc, 2^{[n]^u}|_{≥λ̃_α})`),
the output dits of `(R̃¹)'` being the input dits of `R̃²`, with time `T̃¹ + 2` and `T̃²`, where
`T̃¹ ≤ C_T · 16 log r · u⁴n²(log n)²` and `T̃² ≤ C_T · max(T̄, 1) · u⁴n²(log n)²` (Theorem 4.1,
Item 1, applied to `R̄¹` of time `≤ 16 log r` and to `R̄`). Then the sequential composition
(50) `(R̃ = R̃² ∘ (R̃¹)', Ẽ²_run ⊔ Ẽ¹_run, D̃_in, D̃_out, Ẽ²_det ⊔ (Ẽ¹)'_det)` is a mending
fault-detecting gadget for `R̄(·)` (Definition 5.4) using space `Ñ` (`≤ 3(u+1)n^u`) and time
`T̃¹ + 2 + T̃² ≤ O((T̄ + log r) u⁴ n² (log n)²)`, with a constant depending only on `C_T`. -/
theorem claim_5_6 (CT : ℝ) (hCT : 0 < CT) : ∃ Cc : ℝ, 0 < Cc ∧
    ∀ (Fr Fq : Type) [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
      (ι Kin Kout Nt : Type) [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt]
      (u n Tbar : ℕ), 1 ≤ u → 2 ≤ n →
      ∀ (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
        (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (lamIn lamOut : ℝ) (Rbar : (Kin → Fr) → (Kout → Fr))
        (R1 R2 : Circuit Fq Nt) (e1 e2 e3 : ι → Nt)
        (E1run E1det E2run E2det : Set (Finset (Nt × ℕ))),
        Fintype.card Nt ≤ 3 * (u + 1) * n ^ u →
        WithinTimes E1run R1.T → WithinTimes E1det R1.T →
        WithinTimes E2run R2.T → WithinTimes E2det R2.T →
        IsFDGadget R1 e1 e2 E1run (DCode.ofSub (Fr := Fr) EncIn lamIn)
          (DCode.ofSub (Fr := Fr) EncIn lamIn) E1det {fun x => x} →
        IsMending R1 e1 e2 E1run (DCode.ofSub (Fr := Fr) EncIn lamIn) E1det {fun x => x} →
        IsFDGadget R2 e2 e3 E2run (DCode.ofSub (Fr := Fr) EncIn lamIn)
          (DCode.ofSub (Fr := Fr) EncOut lamOut) E2det {Rbar} →
        (R1.T : ℝ) ≤ CT * (16 * Real.logb 2 (Fintype.card Fr)) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 *
          (Real.logb 2 n) ^ 2 + 2 →
        (R2.T : ℝ) ≤ CT * max (Tbar : ℝ) 1 * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (Real.logb 2 n) ^ 2 →
        IsFDGadget (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run)
            (DCode.ofSub (Fr := Fr) EncIn lamIn) (DCode.ofSub (Fr := Fr) EncOut lamOut)
            (E1det ∪ shiftFam R1.T E2det) {Rbar} ∧
          IsMending (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run)
            (DCode.ofSub (Fr := Fr) EncOut lamOut) (E1det ∪ shiftFam R1.T E2det) {Rbar} ∧
          ((Circuit.seqComp R1 R2).T : ℝ) ≤
            Cc * ((Tbar : ℝ) + Real.logb 2 (Fintype.card Fr)) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 *
              (Real.logb 2 n) ^ 2 := by sorry

end AdvFaultPCP
