-- Prove2me | Theorems.hex_b3.hex_94.Thm_GlobalTheory_DegCnt_InnerIndex_core
-- name    : GlobalTheory.DegCnt.InnerIndex.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:45:57.227854+00:00
-- url     : https://prove2.me/theorems/b394b13b-0a1e-5427-a718-7b7be7ef7273
-- title:
--   Inner Index: core
-- statement:
--   The Inner Index construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagPairInnerLatticeIndicesAndGenerators.lean#L276-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagPairInnerLatticeIndicesAndGenerators.lean#L276-L363

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.UnimodQuot GlobalTheory.DegCnt.Kill
variable (H : HermSpace K V) {X X' : Submodule K V} {Λ : Submodule (𝓞 K) V}
  (hX : ∀ x ∈ X, ∀ y ∈ X, H.B x y = 0) (hX' : ∀ x ∈ X', ∀ y ∈ X', H.B x y = 0)
  (hr : ∀ x ∈ X, (∀ y ∈ X', H.B x y = 0) → x ∈ X') (hr' : ∀ x ∈ X', (∀ y ∈ X, H.B x y = 0) → x ∈ X)
include hX hX' hr hr'

theorem GlobalTheory.DegCnt.InnerIndex.core (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hU : IsUnimod H Λ) {Y : Submodule K V} (hY : X = Y ⊔ X ⊓ X')
    {M L L' Λ₁ A A' : Submodule (𝓞 K) V}
    (eM : M = (Λ ⊓ rs (𝓞 K) (perp H (X ⊓ X'))) ⊔ rs (𝓞 K) (X ⊓ X'))
    (eL : L = rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (Λ ⊔ rs (𝓞 K) X))
    (eL' : L' = rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (Λ ⊔ rs (𝓞 K) X'))
    (e1 : Λ₁ = M ⊓ rs (𝓞 K) (perp H (X ⊔ X')))
    (eA : A = (Λ ⊓ rs (𝓞 K) X) ⊔ rs (𝓞 K) (X ⊓ X')) (eA' : A' = (Λ ⊓ rs (𝓞 K) X') ⊔ rs (𝓞 K) (X ⊓ X')) :
    (idx L Λ₁ : ℝ) * idx (M ⊓ rs (𝓞 K) (X ⊔ X')) (A ⊔ A') = del H (A ⊔ A') ∧ idx L' Λ₁ = idx L Λ₁ ∧
      Λ₁ ≤ L ⊓ L' ∧ idx (L ⊓ L') Λ₁ ≤ idx (M ⊓ rs (𝓞 K) (X ⊔ X')) (A ⊔ A') ∧
      GenBy L Λ₁ (Module.finrank K Y) := by sorry
