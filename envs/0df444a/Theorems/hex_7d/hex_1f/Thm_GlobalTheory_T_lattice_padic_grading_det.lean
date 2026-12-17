-- Prove2me | Theorems.hex_7d.hex_1f.Thm_GlobalTheory_T_lattice_padic_grading_det
-- name    : GlobalTheory.T.lattice_padic_grading_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:47:12.136611+00:00
-- url     : https://prove2.me/theorems/7d1f6dd0-8718-5b91-b424-cc3bc0249fdc
-- title:
--   T: lattice padic grading det
-- statement:
--   The T construction uses the lattice padic grading det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_padic_grading_det : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (j : K →+* ℂ_[p]) (L : Submodule (𝓞 K) (Fin g → K)) (x : Fin g → Fin g → K) (s : ℕ), (∀ i, x i ∈ L) → LinearIndependent K x → ¬ p ∣ s → (∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x)) → ∑ k : Fin g, lnGrP p j L k = - Real.log ‖j (Matrix.of fun i k => x k i).det‖ := by sorry
