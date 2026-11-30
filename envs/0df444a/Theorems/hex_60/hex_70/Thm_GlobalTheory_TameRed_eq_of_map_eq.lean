-- Prove2me | Theorems.hex_60.hex_70.Thm_GlobalTheory_TameRed_eq_of_map_eq
-- name    : GlobalTheory.TameRed.eq_of_map_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:33:39.170455+00:00
-- url     : https://prove2.me/theorems/60700ce6-1b30-5e57-8484-f94af43317f8
-- title:
--   Tame Red: eq of map eq
-- statement:
--   The Tame Red construction uses the eq of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SubMemMaximalIdealIff.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SubMemMaximalIdealIff.lean#L34-L43

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsOfUnityInj
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.TameRed

theorem GlobalTheory.TameRed.eq_of_map_eq {O k : Type} [CommRing O] [IsDomain O] [Field k] (f : O →+* k) {M : ℕ} (hM : (M : k) ≠ 0)
    {x y : O} (hx : x ^ M = 1) (hy : y ^ M = 1) (h : f x = f y) : x = y := by sorry
