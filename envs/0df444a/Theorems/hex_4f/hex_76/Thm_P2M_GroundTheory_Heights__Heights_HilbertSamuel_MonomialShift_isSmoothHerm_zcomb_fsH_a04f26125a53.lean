-- Prove2me | Theorems.hex_4f.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_isSmoothHerm_zcomb_fsH_a04f26125a53
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_isSmoothHerm_zcomb_fsH_a04f26125a53
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:45.072823+00:00
-- url     : https://prove2.me/theorems/4f7613ae-8935-5c0d-9fb1-8b4035237a21
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift is Smooth Herm zcomb fs H a04f26125a53: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift is Smooth Herm zcomb fs H a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift is Smooth Herm zcomb fs H a04f26125a53 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift is Smooth Herm zcomb fs H a04f26125a53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L59-L68

import Mathlib
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_ad.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_isSmoothHerm_zcomb_fsH_a04f26125a53 {A : HermLine ι} (hA : IsSmoothHerm A) (q : ℕ) :
    IsSmoothHerm (HermLine.zcomb A (fsH ι) q 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialShift».«isSmoothHerm_zcomb_fsH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_isSmoothHerm_zcomb_fsH_a04f26125a53
