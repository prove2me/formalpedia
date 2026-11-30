-- Prove2me | Theorems.hex_6e.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_graphEq_552b1209253c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_graphEq_552b1209253c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:42.748508+00:00
-- url     : https://prove2.me/theorems/6eadba4c-7e56-50cc-ae3a-c969f08e1deb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over graph Eq 552b1209253c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over gra
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over graph Eq 552b1209253c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over graph Eq 552b1209253c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L72-L78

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_graphEq_552b1209253c (x : Fin (N + 1) → Ω) (s : Fin m → Ω) {f h : Kleiman.Poly k N} {e : ℕ}
    (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e) (b l : Fin m) :
    mConeMapOver k (graphVec x s) (X ⟨Sum.inr (), b⟩ * baseRename h - X ⟨Sum.inr (), l⟩ * baseRename f) =
      C (s b * aeval x h - s l * aeval x f) * (X (Sum.inr ()) * X baseBlock ^ e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mConeMapOver_graphEq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_graphEq_552b1209253c
