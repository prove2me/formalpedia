-- Prove2me | Theorems.hex_ab.hex_73.Thm_GlobalTheory_GlueQuotPB_isIso_of_isPullback_openCover
-- name    : GlobalTheory.GlueQuotPB.isIso_of_isPullback_openCover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:03:36.288171+00:00
-- url     : https://prove2.me/theorems/ab73c943-9407-5dd3-a207-0b47c549aaa7
-- title:
--   Glue Quot PB: is Iso of is Pullback open Cover
-- statement:
--   The Glue Quot PB construction uses the is Iso of is Pullback open Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackGluedQuotientKernelPairOfCover.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackGluedQuotientKernelPairOfCover.lean#L12-L26

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_ad.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackGluedQuotientKernelPairOfCover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GlueQuotPB

theorem GlobalTheory.GlueQuotPB.isIso_of_isPullback_openCover {X Y : Scheme.{0}} (f : X ⟶ Y) (𝒱 : Y.OpenCover)
    {Z : 𝒱.I₀ → Scheme.{0}} (k : ∀ i, Z i ⟶ X) (g : ∀ i, Z i ⟶ 𝒱.X i)
    (h : ∀ i, IsPullback (k i) (g i) f (𝒱.f i)) (hg : ∀ i, IsIso (g i)) : IsIso f := by sorry
