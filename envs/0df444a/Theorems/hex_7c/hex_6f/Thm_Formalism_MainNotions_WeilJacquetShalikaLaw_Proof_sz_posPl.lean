-- Prove2me | Theorems.hex_7c.hex_6f.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_posPl
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_posPl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:32.252291+00:00
-- url     : https://prove2.me/theorems/7c6ff322-2a15-5bcb-a256-151769717e37
-- title:
--   Proof: sz pos Pl
-- statement:
--   The Proof construction uses the sz pos Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L111-L113

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_posPl {D : D7} {p : ℕ} (hns : ¬ IsSg D p) (t : HH D) (e : ℕ) :
    posPl D p (false, t) e = (false, t + e • hP D p) := by sorry
