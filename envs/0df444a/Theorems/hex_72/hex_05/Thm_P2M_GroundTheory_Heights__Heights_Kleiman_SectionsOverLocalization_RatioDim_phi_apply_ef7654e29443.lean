-- Prove2me | Theorems.hex_72.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:07:09.867228+00:00
-- url     : https://prove2.me/theorems/7205c703-30bb-59d9-b98a-ebfb11db9b9f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim phi apply ef7654e29443: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim phi apply ef76
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim phi apply ef7654e29443 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim phi apply ef7654e29443 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L32-L34

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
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
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443 (f : Kleiman.Poly k N) :
    phi W f = algebraMap (NumbersDVR.MRing (graphIdx N m) k ⧸ W)
      (FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W)) (Ideal.Quotient.mk W (baseRen k N m f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RatioDim».«phi_apply» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
