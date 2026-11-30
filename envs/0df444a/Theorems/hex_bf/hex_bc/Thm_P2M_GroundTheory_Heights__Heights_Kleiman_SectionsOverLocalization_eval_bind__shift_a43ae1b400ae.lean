-- Prove2me | Theorems.hex_bf.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eval_bind__shift_a43ae1b400ae
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eval_bind__shift_a43ae1b400ae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:07.464339+00:00
-- url     : https://prove2.me/theorems/bfbc0d31-c0cb-5bf8-b5bf-b5b063df97b7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eval bind  shift a43ae1b400ae: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eval bind  shift a43ae1b400
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eval bind  shift a43ae1b400ae construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eval bind  shift a43ae1b400ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AltSumEqOfEventually.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AltSumEqOfEventually.lean#L21-L27

import Mathlib
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_65.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastMore
import Definitions.hex_1d.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
import Definitions.hex_03.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreAlt
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_f9.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AltSumEqOfEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
noncomputable section
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eval_bind__shift_a43ae1b400ae (p : MvPolynomial K ℚ) (a z : K → ℚ) :
    eval z (bind₁ (fun k => X k - C (a k)) p) = eval (z - a) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«eval_bind₁_shift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eval_bind__shift_a43ae1b400ae
