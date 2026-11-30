-- Prove2me | Theorems.hex_be.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:38:58.593578+00:00
-- url     : https://prove2.me/theorems/beb22eb6-ad7b-55bd-b6a7-09c971ff3fd0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous aeval of hom e21b3a360e5c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weig
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous aeval of hom e21b3a360e5c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous aeval of hom e21b3a360e5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L14-L28

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c {σ τ M M' R : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid M'] {w : σ → M} {w' : τ → M'} (L : M →+ M')
    (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (L (w v)))
    {p : MvPolynomial σ R} {m : M} (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w' (aeval g p) (L m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isWeightedHomogeneous_aeval_of_hom» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c
