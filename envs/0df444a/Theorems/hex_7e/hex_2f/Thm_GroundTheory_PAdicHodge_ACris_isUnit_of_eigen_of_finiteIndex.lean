-- Prove2me | Theorems.hex_7e.hex_2f.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_eigen_of_finiteIndex
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_of_eigen_of_finiteIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:58:38.440414+00:00
-- url     : https://prove2.me/theorems/7e2f4677-0e8e-5e85-8008-f7c1e64a7343
-- title:
--   ACris: is Unit of eigen of finite Index
-- statement:
--   The ACris construction uses the is Unit of eigen of finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracNorm.lean#L15-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracNorm.lean#L15-L59

import Mathlib
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {G R F : Type*} [Group G] [CommRing R] [IsDomain R] [CommRing F]

theorem GroundTheory.PAdicHodge.ACris.isUnit_of_eigen_of_finiteIndex (A : G → R →+* R) (hA1 : A 1 = RingHom.id R)
    (hAmul : ∀ g h, A (g * h) = (A g).comp (A h)) (s : F →+* R) (hAs : ∀ g c, A g (s c) = s c)
    (hunit : ∀ x : R, x ≠ 0 → (∀ g, ∃ c, A g x = s c * x) → IsUnit x)
    (H : Subgroup G) [H.FiniteIndex] {b : R} (hb0 : b ≠ 0) (hb : ∀ σ ∈ H, ∃ c, A σ b = s c * b) :
    IsUnit b := by sorry
