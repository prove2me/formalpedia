-- Prove2me | Theorems.hex_4b.hex_86.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeStabilizers_mem_stdLat
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.mem_stdLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:03.543657+00:00
-- url     : https://prove2.me/theorems/4b86d6ce-5021-5d85-b93a-890564b61e78
-- title:
--   Self Dual Lattice Stabilizers: mem std Lat
-- statement:
--   The Self Dual Lattice Stabilizers construction uses the mem std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerLattices.lean#L96-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerLattices.lean#L96-L121

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers
open scoped TensorProduct Pointwise
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.mem_stdLat (E : Type) [Field E] (M : ℕ) (y : Fin M → E) :
    y ∈ stdLat E M ↔ ∀ i, IsIntegral ℤ (y i) := by sorry
