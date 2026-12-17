-- Prove2me | Theorems.hex_ca.hex_dd.Thm_GlobalTheory_FlagPush_interPoly_swap_adjacent
-- name    : GlobalTheory.FlagPush.interPoly_swap_adjacent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:42:18.68792+00:00
-- url     : https://prove2.me/theorems/cadd6689-71fa-5179-a923-faee2febf2ca
-- title:
--   Flag Push: inter Poly swap adjacent
-- statement:
--   The Flag Push construction uses the inter Poly swap adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpaceIntersectionNumberAdjacentSwapNeg.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpaceIntersectionNumberAdjacentSwapNeg.lean#L19-L43

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_8b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubleSpaceOfGenericFunctionFieldPairStatement
import Definitions.hex_ff.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorsDoubleFlagSpaceStatement
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPairFlagsDifferingOneStepStatement
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlmostLowerTriangularOfShearParabolicStatement
import Definitions.hex_f7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSwapOfDoubleSpaceStatement
import Definitions.hex_24.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceSmallOfFunctionFieldEmbedsRatFuncStatement
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceIntersectionNumberAdjacentSwapNeg
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.interPoly_swap_adjacent : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ (gr : Root m → Y.Dv), IsGraded E' gr → ∀ (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ Q : MvPolynomial (Root m) ℝ, Y.interPoly gr (rename (Equiv.swap (⟨τ, a⟩ : Root m) ⟨τ, b⟩) Q) = - Y.interPoly gr Q := by sorry
