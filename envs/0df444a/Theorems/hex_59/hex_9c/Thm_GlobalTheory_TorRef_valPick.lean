-- Prove2me | Theorems.hex_59.hex_9c.Thm_GlobalTheory_TorRef_valPick
-- name    : GlobalTheory.TorRef.valPick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:41:41.672597+00:00
-- url     : https://prove2.me/theorems/599cb799-6486-5f0d-9d81-8121a027e6b7
-- title:
--   Tor Ref: val Pick
-- statement:
--   The Tor Ref construction uses the val Pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeTraitHolds.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeTraitHolds.lean#L20-L54

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSectionsStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLevelZeroSectionsStatement
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelationStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
import Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.valPick : ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (n : ℕ)
    (d : Fin n → FractionRing W),
    (∃ c : Fin n → W, ∀ i, algebraMap W (FractionRing W) (c i) = d i) ∨
    ∃ (a : W) (c : Fin n → W) (j : Fin n), a ∈ maximalIdeal W ∧ c j = 1 ∧
      ∀ i, algebraMap W (FractionRing W) (c i) = algebraMap W (FractionRing W) a * d i := by sorry
