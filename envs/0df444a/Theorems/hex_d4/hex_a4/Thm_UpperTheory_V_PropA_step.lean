-- Prove2me | Theorems.hex_d4.hex_a4.Thm_UpperTheory_V_PropA_step
-- name    : UpperTheory.V.PropA.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:07.121454+00:00
-- url     : https://prove2.me/theorems/d4a46080-1b8d-4186-ab03-833b40277443
-- title:
--   Prop A: step
-- statement:
--   The Prop A construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ImportsMore.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ImportsMore.lean#L9-L22

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_f8.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenComp
import Definitions.hex_cf.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsTer
import Definitions.hex_e0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLen
import Definitions.hex_a5.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA

theorem UpperTheory.V.PropA.step :
    ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] (R : ℕ) (w : Module.End ℤ_[l] X), GenBy l R X → InPow 2 (w - 1) →
      cokLen (w ^ l - 1) ≤ cokLen (w - 1) + R := by sorry
