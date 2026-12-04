-- Prove2me | Theorems.hex_7a.hex_d9.Thm_GlobalTheory_Mass_LineMass_sub_count
-- name    : GlobalTheory.Mass.LineMass.sub_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:07:19.342145+00:00
-- url     : https://prove2.me/theorems/7ad9a91d-53e6-5119-89bb-e92ad7597571
-- title:
--   Line Mass: sub count
-- statement:
--   The Line Mass construction uses the sub count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLine.lean#L37-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLine.lean#L37-L107

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLine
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
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.LineMass

theorem GlobalTheory.Mass.LineMass.sub_count {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h1 : Module.finrank K V = 1)
    (M : Submodule (𝓞 K) V) (hM : Submodule.IsLattice K M) (X : ℕ) :
    {N : Submodule (𝓞 K) V | N ≤ M ∧ idxN M N ≠ 0 ∧ idxN M N ≤ X}.encard ≤
      {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ X}.encard := by sorry
