-- Prove2me | Theorems.hex_7d.hex_ba.Thm_GlobalTheory_ThetaRank_Model_complex_rational_tmul_coord
-- name    : GlobalTheory.ThetaRank.Model.complex_rational_tmul_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:01:20.747584+00:00
-- url     : https://prove2.me/theorems/7dba1a87-f8c2-5945-9a32-553bea00bc99
-- title:
--   Model: complex rational tmul coord
-- statement:
--   The Model construction uses the complex rational tmul coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L244-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L244-L245

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open GlobalTheory.ThetaRank.Model

theorem GlobalTheory.ThetaRank.Model.complex_rational_tmul_coord (z : ℂ) (w : Fin 2 → ℚ) (a : Fin 2) : c2 (z ⊗ₜ[ℤ] w) a = z * w a := by sorry
