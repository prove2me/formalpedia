-- Prove2me | Theorems.hex_80.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_smul_of_homog_bc052f8e3b71
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_smul_of_homog_bc052f8e3b71
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:16.123498+00:00
-- url     : https://prove2.me/theorems/807ccdd3-9645-5e29-9b0c-10b5f3f753b9
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval smul of homog bc052f8e3b71: P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval smul of homog bc052f8e3b71
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval smul of homog bc052f8e3b71 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval smul of homog bc052f8e3b71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L27-L41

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_smul_of_homog_bc052f8e3b71 {S : Type*} [CommRing S] {g : MRing (fun _ : Unit => T)} {d : ℕ}
    (hg : IsMultiHomog g (fun _ => d)) (c : S) (z : (Σ _ : Unit, T) → S) :
    aeval (fun p => c * z p) g = c ^ d * aeval z g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«aeval_smul_of_homog» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_smul_of_homog_bc052f8e3b71
