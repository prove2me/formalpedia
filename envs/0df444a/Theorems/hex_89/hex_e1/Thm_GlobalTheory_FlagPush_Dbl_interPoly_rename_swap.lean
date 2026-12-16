-- Prove2me | Theorems.hex_89.hex_e1.Thm_GlobalTheory_FlagPush_Dbl_interPoly_rename_swap
-- name    : GlobalTheory.FlagPush.Dbl.interPoly_rename_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:32:48.655928+00:00
-- url     : https://prove2.me/theorems/89e120bd-c2cc-5860-a4c0-bc62082c64ba
-- title:
--   Dbl: inter Poly rename swap
-- statement:
--   The Dbl construction uses the inter Poly rename swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberSwapOfDoubleSpace.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberSwapOfDoubleSpace.lean#L17-L54

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_30.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAntisymmOfDoublePointSymmMultilinearStatement
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDimStatement
import Definitions.hex_27.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpaceStatement
import Definitions.hex_de.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZeroStatement
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumConsEqMulOfEffectiveDivisorSuppSectionStatement
import Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceSectionIntersectionNumberEqBaseStatement
import Definitions.hex_94.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSwapOfDoubleSpace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.Dbl

theorem GlobalTheory.FlagPush.Dbl.interPoly_rename_swap : ∀ (F : Type) [Field F] (Y : Var F) (W : Dbl Y), W.Small → ∀ (κ : Type) (a b : κ), a ≠ b → ∀ (gr : κ → Y.Dv) (D₁ D₂ : κ → CartierDiv W.Z) (Θ : CartierDiv W.Z), (∀ x, IsPull W.p₁ (D₁ x) (gr x)) ∧ (∀ x, IsPull W.p₂ (D₂ x) (gr x)) ∧ (∀ x, x ≠ a → x ≠ b → toPic (D₁ x) = toPic (D₂ x)) ∧ toPic (D₁ a) + toPic (D₁ b) = toPic (D₂ a) + toPic (D₂ b) ∧ toPic Θ = toPic (D₂ b) - toPic (D₁ a) ∧ Θ.Eff ∧ (Θ.supp : Set W.Z) = Set.range W.δ → ∀ Q : MvPolynomial κ ℝ, Y.interPoly gr (rename (Equiv.swap a b) Q) = - Y.interPoly gr Q := by sorry
