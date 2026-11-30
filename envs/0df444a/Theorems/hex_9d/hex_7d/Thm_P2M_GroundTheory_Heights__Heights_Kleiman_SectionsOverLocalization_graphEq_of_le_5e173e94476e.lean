-- Prove2me | Theorems.hex_9d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphEq_of_le_5e173e94476e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphEq_of_le_5e173e94476e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:58.254125+00:00
-- url     : https://prove2.me/theorems/9d7df834-abe4-4311-ad7b-d908a6105468
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Eq of le 5e173e94476e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Eq of le 5e173e94476e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Eq of le 5e173e94476e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Eq of le 5e173e94476e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L80-L95

import Mathlib
import Definitions.hex_96.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PLineBundleRestrict
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_fb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverBaseRename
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
universe u w
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphEq_of_le_5e173e94476e {K' : Type} [Field K'] [Algebra k K'] {x : Fin (N + 1) → Ω} {s : Fin m → Ω}
    {x' : Fin (N + 1) → K'} {s' : Fin m → K'}
    (hle : mIdealOver k (graphVec x s) ≤ mIdealOver k (graphVec x' s')) {f h : Kleiman.Poly k N} {e : ℕ}
    (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e) (b l : Fin m)
    (hx : s b * aeval x h = s l * aeval x f) : s' b * aeval x' h = s' l * aeval x' f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphEq_of_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphEq_of_le_5e173e94476e
