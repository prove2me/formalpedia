-- Prove2me | Theorems.hex_6c.hex_ea.Thm_GlobalTheory_T_intAtAdele_mul_of_placeComponent_eq_zero
-- name    : GlobalTheory.T.intAtAdele_mul_of_placeComponent_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:06:32.066176+00:00
-- url     : https://prove2.me/theorems/6cea5f89-b6dd-51a1-99a2-a0c6095b1a8e
-- title:
--   T: int At Adele mul of place Component eq zero
-- statement:
--   The T construction uses the int At Adele mul of place Component eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtAdeleMulOfPlaceComponentEqZeroStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtAdeleMulOfPlaceComponentEqZeroStatement.lean#L10-L11

import Mathlib
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtAdeleMulOfPlaceComponentEqZero
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_97.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtAdeleMulOfPlaceComponentEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intAtAdele_mul_of_placeComponent_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (Q : HeightOneSpectrum (𝓞 E)), Formalism.L2.Col.IsOver v Q → ∀ a : TensorProduct F E (FiniteAdeleRing (𝓞 F) F), Formalism.UG.prV (E := E) v a = 0 → ∀ c : E, Formalism.L2.Col.IntAtA (F := F) Q (Formalism.L2.Col.iA F E c * a) := by sorry
