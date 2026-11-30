-- Prove2me | Theorems.hex_65.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrictData_scale_ad1be8916f22
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrictData_scale_ad1be8916f22
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:54.422309+00:00
-- url     : https://prove2.me/theorems/65a1f1b7-4166-5e6e-a41b-9cabaf788c78
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restrict Data scale ad1be8916f22: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restrict Data scale ad1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restrict Data scale ad1be8916f22 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restrict Data scale ad1be8916f22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L44-L53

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
variable {k : Type u} [Field k] {K' : Type w} [Field K'] [Algebra k K'] {N : ℕ} {y : Fin (N + 1) → K'}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrictData_scale_ad1be8916f22 {Ω : Type w} [Field Ω] [Algebra k Ω] {x : Fin (N + 1) → Ω}
    {Q : Kleiman.SubSystem k x Ω} {hxy : ∀ i, y i ≠ 0 → x i ≠ 0} {P : Kleiman.LineBundle k y} {r : Ω → K'}
    (hr : Kleiman.RestrictData Q hxy P.toSubSystem r) (μ : K') (hμ : μ ≠ 0) :
    Kleiman.RestrictData Q hxy (scaleBundle P μ hμ).toSubSystem (fun q => μ * r q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«restrictData_scale» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrictData_scale_ad1be8916f22
