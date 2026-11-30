-- Prove2me | Theorems.hex_77.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_ringHom_aeval_1cf643aaa8ce
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_ringHom_aeval_1cf643aaa8ce
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:40.65082+00:00
-- url     : https://prove2.me/theorems/77ddac39-f46c-5253-a722-511042e77d75
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective ring Hom aeval 1cf643aaa8ce: P2 M Ground Theory Heights  Heights Vertical Point Surjective ring Hom aeval 1cf643aaa8ce
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective ring Hom aeval 1cf643aaa8ce construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective ring Hom aeval 1cf643aaa8ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L19-L25

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_ringHom_aeval_1cf643aaa8ce {A A' : Type*} [CommRing A] [CommRing A'] [Algebra ℤ A] (f : A →+* A')
    (z : (Σ _ : Unit, T) → A) (g : MRing (fun _ : Unit => T)) :
    f (aeval z g) = aeval (fun p => f (z p)) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«ringHom_aeval» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_ringHom_aeval_1cf643aaa8ce
