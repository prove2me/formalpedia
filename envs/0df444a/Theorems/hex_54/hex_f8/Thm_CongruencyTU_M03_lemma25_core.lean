-- Prove2me | Theorems.hex_54.hex_f8.Thm_CongruencyTU_M03_lemma25_core
-- name    : CongruencyTU.M03.lemma25_core
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:04.012972+00:00
-- url     : https://prove2.me/theorems/54f8cf0e-cb95-5e09-8726-7fa8ed9d69b5
-- title:
--   Confinement by one additional TU row
-- statement:
--   Assume the compression and elementary decomposition properties of Lemmas 8 and 7. For a valid R-CCTUF instance, let K = m − |R| and let d be TU-appendable. Given a relaxed point x₀ and a minimizer x* of d over the relaxation with the extra constraint −dᵀx ≤ K − dᵀx₀, feasibility is equivalent to feasibility with dᵀx between dᵀx* and dᵀx* + K, inclusive.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_58.hex_82.Def_CongruencyTU_M03Data
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03P CongruencyTURam.Call

theorem CongruencyTU.M03.lemma25_core (h8 : CompressionSpec) (h7 : DecompositionSpec)
    (Q : RInst) (hQ : Q.Valid) {d : Fin Q.n → ℤ}
    (hd : IsTUAppendable Q.T d) (x0 xs : Fin Q.n → ℤ) (h0 : Q.T *ᵥ x0 ≤ Q.b)
    (hxs : cutMat Q.T d *ᵥ xs ≤ cutRhs Q.b (((Q.m - Q.R.card : ℕ) : ℤ) - d ⬝ᵥ x0))
    (hmin : ∀ x, cutMat Q.T d *ᵥ x ≤ cutRhs Q.b (((Q.m - Q.R.card : ℕ) : ℤ) - d ⬝ᵥ x0) →
      d ⬝ᵥ xs ≤ d ⬝ᵥ x) :
    Q.Feasible ↔ ∃ x, Q.IsSol x ∧ d ⬝ᵥ xs ≤ d ⬝ᵥ x ∧
      d ⬝ᵥ x ≤ d ⬝ᵥ xs + ((Q.m - Q.R.card : ℕ) : ℤ) := by sorry
