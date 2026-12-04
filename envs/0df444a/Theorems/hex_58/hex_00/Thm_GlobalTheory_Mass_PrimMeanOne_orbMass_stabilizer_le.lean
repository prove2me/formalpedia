-- Prove2me | Theorems.hex_58.hex_00.Thm_GlobalTheory_Mass_PrimMeanOne_orbMass_stabilizer_le
-- name    : GlobalTheory.Mass.PrimMeanOne.orbMass_stabilizer_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:07:43.025714+00:00
-- url     : https://prove2.me/theorems/58004a6d-4b45-5508-8833-c4d37914ee38
-- title:
--   Prim Mean One: orb Mass stabilizer le
-- statement:
--   The Prim Mean One construction uses the orb Mass stabilizer le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbMassStabilizerLe.lean#L17-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbMassStabilizerLe.lean#L17-L131

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassSubspaceCyclicDiscriminantLe
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponentStatement
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLineStatement
import Definitions.hex_83.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardHermitianLatticesGluedAlongLineStatement
import Definitions.hex_db.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbMassStabilizerLe
import Theorems.hex_63.hex_c1.Thm_GlobalTheory_Mass_FixedSub_orbMass_stabilizer_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.PrimMeanOne
open GlobalTheory.Mass.FixedSub GlobalTheory.Mass.PrimMean

theorem GlobalTheory.Mass.PrimMeanOne.orbMass_stabilizer_le (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hK : IsCMUnram K) (hs : h.IsSymm) (hp : PD h) (U : Submodule K V) (n N₀ : ℕ) (T : 𝓞 K) (hT : T ≠ 0)
    (dW : Module.finrank K (perp h U) = 1) :
    orbMass (MulAction.stabilizer (isom h) U) {L : Submodule (𝓞 K) V | IsIntLat h L ∧ discN h L = N₀ ∧
      (∃ t : Finset V, t.card ≤ 1 ∧ dual h L = L ⊔ Submodule.span (𝓞 K) (t : Set _)) ∧
      (∀ x ∈ dual h L, T • x ∈ L) ∧ discN (hRes h U) (latIn U L) = n} ≤
    orbMass (isom (hRes h U)) (latsDisc (R := 𝓞 K) (hRes h U) n) *
      (∑ n' ∈ Finset.Icc 1 (n * N₀), orbMass (isom (hRes h (perp h U)))
        (latsDisc (R := 𝓞 K) (hRes h (perp h U)) n')) *
      ((Ideal.absNorm (Ideal.span {T}) * n : ℕ) : ℝ≥0∞) := by sorry
