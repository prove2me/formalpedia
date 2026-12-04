-- Prove2me | Theorems.hex_b2.hex_50.Thm_GlobalTheory_Mass_exists_orthoLattice_of_unimodular
-- name    : GlobalTheory.Mass.exists_orthoLattice_of_unimodular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:56:01.339174+00:00
-- url     : https://prove2.me/theorems/b25089db-04d9-5a3d-ab98-4ffa00182fc5
-- title:
--   Mass: exists ortho Lattice of unimodular
-- statement:
--   The Mass construction uses the exists ortho Lattice of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalLatticeOfUnimodularLandherr.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalLatticeOfUnimodularLandherr.lean#L11-L12

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCMFieldOfStar
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherr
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
open GlobalTheory GlobalTheory.Mass

theorem GlobalTheory.Mass.exists_orthoLattice_of_unimodular : ∀ (K : Type) [Field K] [NumberField K] [StarRing K], IsCMUnram K → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) := by sorry
