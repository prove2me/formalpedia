-- Prove2me | Theorems.hex_a3.hex_27.Thm_KStar_Ram_finrank_complIntegers
-- name    : KStar.Ram.finrank_complIntegers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:22:40.208109+00:00
-- url     : https://prove2.me/theorems/a327412b-ce3e-579f-b334-362e719bfd28
-- title:
--   Ram: finrank compl Integers
-- statement:
--   The Ram construction uses the finrank compl Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ComplY.lean#L212-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ComplY.lean#L212-L251

import Definitions.hex_4c.hex_84.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplDefY
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
import Definitions.hex_95.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_EmbDefY
import Definitions.hex_1a.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_SplitDef
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open NumberField IsDedekindDomain IsLocalRing
variable {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
  (l : ℕ) [Fact l.Prime] [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})]

theorem KStar.Ram.finrank_complIntegers [Algebra ℤ_[l] (w.adicCompletionIntegers E)] :
    Module.IsTorsionFree ℤ_[l] (w.adicCompletionIntegers E) ∧
      Module.Finite ℤ_[l] (w.adicCompletionIntegers E) ∧
      Module.Free ℤ_[l] (w.adicCompletionIntegers E) ∧
      Module.finrank ℤ_[l] (w.adicCompletionIntegers E) =
        w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := by sorry
