-- Prove2me | Theorems.hex_53.hex_3d.Thm_GlobalTheory_T_exists_ramification_completeDVR_valuation_eq_mul
-- name    : GlobalTheory.T.exists_ramification_completeDVR_valuation_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:58:23.305403+00:00
-- url     : https://prove2.me/theorems/533d825f-c27f-5b1b-8dec-d5d2cff05eb5
-- title:
--   T: exists ramification complete DVR valuation eq mul
-- statement:
--   The T construction uses the exists ramification complete DVR valuation eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRamificationCompleteDVRValuationEqMulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRamificationCompleteDVRValuationEqMulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRamificationCompleteDVRValuationEqMul
import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_23.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRamificationCompleteDVRValuationEqMulStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ramification_completeDVR_valuation_eq_mul : ∀ (K : Type) [Field K] [NumberField K] (𝔓 : HeightOneSpectrum (𝓞 K)) (T : CDVR) (iK : K →+* T.Fr), (∀ z : K, iK z ∈ Set.range (algebraMap T.V T.Fr) ↔ 𝔓.valuation K z ≤ 1) → ∃ e : ℕ, 0 < e ∧ ∀ z : K, vV T.V (iK z) = (e : ℤ) * vAdd 𝔓 z := by sorry
