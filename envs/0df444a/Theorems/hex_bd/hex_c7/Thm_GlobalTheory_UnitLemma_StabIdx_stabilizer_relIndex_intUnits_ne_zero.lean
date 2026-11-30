-- Prove2me | Theorems.hex_bd.hex_c7.Thm_GlobalTheory_UnitLemma_StabIdx_stabilizer_relIndex_intUnits_ne_zero
-- name    : GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:15:57.314364+00:00
-- url     : https://prove2.me/theorems/bdc730dd-b156-55f8-978c-fc9eb74b07c2
-- title:
--   Stab Idx: stabilizer rel Index int Units ne zero
-- statement:
--   The Stab Idx construction uses the stabilizer rel Index int Units ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZero.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZero.lean#L126-L133

import Mathlib
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralClosureFgFiniteEtaleDvrStatement
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.StabIdx
variable {O E A : Type} [CommRing O] [Field E] [CommRing A] [Algebra O A] [Algebra E A]
variable [IsDomain O] [Algebra O E] [IsFractionRing O E] [IsScalarTower O E A]

theorem GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero : ∀ (O E A : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field E] [Algebra O E]
    [IsFractionRing O E] [CommRing A] [Algebra O A] [Algebra E A] [IsScalarTower O E A]
    [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable →
    ∀ L : stLat O E g, (MulAction.stabilizer Aˣ L).relIndex (intUnits O A) ≠ 0 := by sorry
