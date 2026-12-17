-- Prove2me | Theorems.hex_98.hex_f4.Thm_GlobalTheory_LevLift_card_eq
-- name    : GlobalTheory.LevLift.card_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:18:00.298606+00:00
-- url     : https://prove2.me/theorems/98f44bcf-10df-5b23-bc52-731edd7db1ae
-- title:
--   Lev Lift: card eq
-- statement:
--   The Lev Lift construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueSymplecticLevelLiftClosedPoint.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueSymplecticLevelLiftClosedPoint.lean#L49-L55

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_8d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTorsionLift
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_cc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueSymplecticLevelLiftClosedPoint
import Theorems.hex_54.hex_20.Thm_GlobalTheory_FrameBasis_IsBas_card_eq
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_FrameCmp_Cmp_card_eq
import Theorems.hex_72.hex_10.Thm_GlobalTheory_FrameCmp_GeoCmp_card_eq
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_FrameGen_card_eq
import Theorems.hex_3a.hex_f3.Thm_GlobalTheory_ResultantNorm_card_eq
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.LevLift
variable {G : Type} [CommGroup G] {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} [NeZero n] (f : (J → ℤ) → G)
  (hadd : ∀ a b, f (a + b) = f a * f b) (hker : ∀ a, f a = 1 ↔ ∃ b, a = n • b)
include hadd hker

theorem GlobalTheory.LevLift.card_eq (htors : ∀ a, f a ^ n = 1) (hsurj : ∀ x : G, x ^ n = 1 → ∃ a, f a = x) :
    Nat.card {x : G // x ^ n = 1} = n ^ Fintype.card J := by sorry
