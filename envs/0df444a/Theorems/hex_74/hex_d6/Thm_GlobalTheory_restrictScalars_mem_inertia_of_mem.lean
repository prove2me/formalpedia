-- Prove2me | Theorems.hex_74.hex_d6.Thm_GlobalTheory_restrictScalars_mem_inertia_of_mem
-- name    : GlobalTheory.restrictScalars_mem_inertia_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:00.86596+00:00
-- url     : https://prove2.me/theorems/74d691a7-f30a-5f17-9ad4-c0f3cc51b6e7
-- title:
--   Global Theory: restrict Scalars mem inertia of mem
-- statement:
--   The Global Theory construction uses the restrict Scalars mem inertia of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPotentialGoodReductionOfFiniteImageInertia.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPotentialGoodReductionOfFiniteImageInertia.lean#L19-L29

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_e7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndCommStatement
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionKillingFiniteTateModuleImagStatement
import Definitions.hex_19.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingOfIsAboveStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndCharStatement
import Definitions.hex_1a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisRepresentationTateModuleBaseChangeEqOneIffStatement
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.restrictScalars_mem_inertia_of_mem {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] (V : ValuationSubring Ω) (σ : Ω ≃ₐ[L] Ω)
    (h : σ ∈ inertia L V) : σ.restrictScalars K ∈ inertia K V := by sorry
