-- Prove2me | Theorems.hex_a4.hex_28.Thm_GlobalTheory_RatInt_intAt_of_intAtA
-- name    : GlobalTheory.RatInt.intAt_of_intAtA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:21:32.420412+00:00
-- url     : https://prove2.me/theorems/a4284cde-81a4-5775-8bfc-ad60e74e69c5
-- title:
--   Rat Int: int At of int At A
-- statement:
--   The Rat Int construction uses the int At of int At A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralAtOfAdelicIntegralAt.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralAtOfAdelicIntegralAt.lean#L44-L49

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.L2.Col
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.RatInt

theorem GlobalTheory.RatInt.intAt_of_intAtA : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : HeightOneSpectrum (𝓞 E)) (x : E), IntAtA (F := F) P (iA F E x) → IntAt P x := by sorry
