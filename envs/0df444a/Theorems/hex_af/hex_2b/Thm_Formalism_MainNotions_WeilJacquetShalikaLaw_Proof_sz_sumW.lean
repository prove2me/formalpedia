-- Prove2me | Theorems.hex_af.hex_2b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_sumW
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_sumW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:40.657258+00:00
-- url     : https://prove2.me/theorems/af2bf744-8951-5afe-98e4-3d8d6c78da3f
-- title:
--   Proof: sz sum W
-- statement:
--   The Proof construction uses the sz sum W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L146-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L146-L163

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

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_sumW {D : D7} {L : SizeData₂ D} (hK : KindA D L) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (hw : 0 ≤ L.sc.w'' D.R.n) :
    ∑ t : HH D, wPl D j (false, t) ≤
      2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n := by sorry
