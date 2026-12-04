-- Prove2me | Theorems.hex_9d.hex_59.Thm_GlobalTheory_SiegDim_card_torsion_of_level
-- name    : GlobalTheory.SiegDim.card_torsion_of_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:42.86193+00:00
-- url     : https://prove2.me/theorems/9d596af9-bcc0-5bcd-ab2d-14f6d4046c13
-- title:
--   Sieg Dim: card torsion of level
-- statement:
--   The Sieg Dim construction uses the card torsion of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SiegelSmoothOfRelativeDimensionCharZero.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SiegelSmoothOfRelativeDimensionCharZero.lean#L19-L45

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZero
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
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SiegDim

theorem GlobalTheory.SiegDim.card_torsion_of_level {G J : Type} [Group G] [Fintype J] (k : ℕ) (hk : k ≠ 0) (l : (J → ℤ) → G)
    (hadd : ∀ a b, l (a + b) = l a * l b) (htors : ∀ a, l a ^ k = 1)
    (hker : ∀ a, l a = 1 ↔ ∃ b, a = k • b) (hsurj : ∀ g : G, g ^ k = 1 → ∃ a, l a = g) :
    Nat.card {g : G // g ^ k = 1} = k ^ Fintype.card J := by sorry
