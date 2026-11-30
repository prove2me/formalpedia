-- Prove2me | Theorems.hex_51.hex_f5.Thm_GlobalTheory_BadShare_Basic_coeff_eJ
-- name    : GlobalTheory.BadShare.Basic.coeff_eJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:23:25.699796+00:00
-- url     : https://prove2.me/theorems/51f5ef39-90df-4215-9f2e-0f8ca320d4f3
-- title:
--   Basic: coeff e J
-- statement:
--   The Basic construction uses the coeff e J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharIdemOfIsSeries.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharIdemOfIsSeries.lean#L176-L203

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
open Formalism.MainNotions.ArithmeticCylinders

theorem GlobalTheory.BadShare.Basic.coeff_eJ (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (s k : ℕ) (hN : N = k + 2 * s + 1) (h : s + k < N) (x : GG g N) :
    (eJ g N k s ψ).coeff x = (levOfChar ψ hψ N true s k h).e x := by sorry
