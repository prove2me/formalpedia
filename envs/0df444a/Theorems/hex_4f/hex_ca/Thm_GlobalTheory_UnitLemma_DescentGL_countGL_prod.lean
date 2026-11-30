-- Prove2me | Theorems.hex_4f.hex_ca.Thm_GlobalTheory_UnitLemma_DescentGL_countGL_prod
-- name    : GlobalTheory.UnitLemma.DescentGL.countGL_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:14:53.38715+00:00
-- url     : https://prove2.me/theorems/4fca5f4c-c7a5-5bba-b84a-5b082caa51e7
-- title:
--   Descent GL: count GL prod
-- statement:
--   The Descent GL construction uses the count GL prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightedCountStableLatticesProductDescentGL.lean#L25-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightedCountStableLatticesProductDescentGL.lean#L25-L65

import Mathlib
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_4b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumOrbitsCountingPrincipleFiniteFibresStatement
import Definitions.hex_50.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticeOrbitCountEqSumOrbitsStatement
import Definitions.hex_d7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerStableLatticeLeIntegralUnitsSubgroupStatement
import Definitions.hex_7f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZeroStatement
import Definitions.hex_b6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitOrbitsStableLatticesSeparableStatement
import Definitions.hex_45.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairProjectionSmulUnitsStatement
import Definitions.hex_23.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardFibreStableLatticePairProjectionStatement
import Definitions.hex_fb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerStableLatticePairRelIndexIntegralUnitsStatement
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairOrbitsFiniteAndCardProdStatement
import Definitions.hex_6c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.DescentGL
open GlobalTheory.UnitLemma

theorem GlobalTheory.UnitLemma.DescentGL.countGL_prod : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (A₁ A₂ : Type) [CommRing A₁] [CommRing A₂] [Algebra E A₁] [Algebra E A₂] [Algebra O A₁] [Algebra O A₂] [IsScalarTower O E A₁] [IsScalarTower O E A₂] [Module.Finite E A₁] [Module.Finite E A₂] (g₁ : A₁) (g₂ : A₂), ((LinearMap.mulLeft E g₁).charpoly * (LinearMap.mulLeft E g₂).charpoly).Separable → countGL O E ((g₁, g₂) : A₁ × A₂) = (Nat.card (IsLocalRing.ResidueField O) : ℚ) ^ val O (resultant (LinearMap.mulLeft E g₁).charpoly (LinearMap.mulLeft E g₂).charpoly) * (countGL O E g₁ * countGL O E g₂) := by sorry
