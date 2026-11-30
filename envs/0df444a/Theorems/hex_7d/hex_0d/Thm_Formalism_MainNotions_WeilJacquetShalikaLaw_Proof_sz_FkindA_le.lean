-- Prove2me | Theorems.hex_7d.hex_0d.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_FkindA_le
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_FkindA_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:10:35.275496+00:00
-- url     : https://prove2.me/theorems/7d0d2230-489e-5c1f-8966-f4e37577c122
-- title:
--   Proof: sz Fkind A le
-- statement:
--   The Proof construction uses the sz Fkind A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L115-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L115-L139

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

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_FkindA_le {D : D7} (j p : ℕ) (hns : ¬ IsSg D p) :
    FkindA D j p ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) * (((D.R.k : ℝ) - 1) * ∑ t : HH D, wPl D j (false, t)) := by sorry
