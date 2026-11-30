-- Prove2me | Theorems.hex_a4.hex_c2.Thm_GlobalTheory_RootsOfUnityClose_eq_of_pow_eq_one_of_norm_sub_lt_one
-- name    : GlobalTheory.RootsOfUnityClose.eq_of_pow_eq_one_of_norm_sub_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:26:11.777373+00:00
-- url     : https://prove2.me/theorems/a4c25571-15f5-4c45-af31-3e15f7281405
-- title:
--   Roots Of Unity Close: eq of pow eq one of norm sub lt one
-- statement:
--   The Roots Of Unity Close construction uses the eq of pow eq one of norm sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfNormSubLtOne.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfNormSubLtOne.lean#L39-L61

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootsOfUnityClose

theorem GlobalTheory.RootsOfUnityClose.eq_of_pow_eq_one_of_norm_sub_lt_one {l : ℕ} [Fact l.Prime] {m : ℕ} (hm : 0 < m)
    (hl : ¬ l ∣ m) {a b : Formalism.BasicNotions.Loc.Om l} (ha : a ^ m = 1) (hb : b ^ m = 1)
    (hab : ‖a - b‖ < 1) : a = b := by sorry
