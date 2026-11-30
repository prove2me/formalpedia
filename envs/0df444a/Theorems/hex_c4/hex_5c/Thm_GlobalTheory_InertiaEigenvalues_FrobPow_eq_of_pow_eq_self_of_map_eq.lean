-- Prove2me | Theorems.hex_c4.hex_5c.Thm_GlobalTheory_InertiaEigenvalues_FrobPow_eq_of_pow_eq_self_of_map_eq
-- name    : GlobalTheory.InertiaEigenvalues.FrobPow.eq_of_pow_eq_self_of_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:55:02.214643+00:00
-- url     : https://prove2.me/theorems/c45c3862-5a52-4604-8c76-704a3436fc8f
-- title:
--   Frob Pow: eq of pow eq self of map eq
-- statement:
--   The Frob Pow construction uses the eq of pow eq self of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsForallEqPowOfPowEqSelf.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsForallEqPowOfPowEqSelf.lean#L12-L25

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusPowerEmbeddings
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FrobPow
open Polynomial

theorem GlobalTheory.InertiaEigenvalues.FrobPow.eq_of_pow_eq_self_of_map_eq {O k : Type} [CommRing O] [IsDomain O] [Field k]
    (φ : O →+* k) (q : ℕ) (hq : (q : k) = 0) {y z : O} (hy : y ^ q = y) (hz : z ^ q = z)
    (h : φ y = φ z) : y = z := by sorry
