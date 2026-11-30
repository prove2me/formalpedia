-- Prove2me | Theorems.hex_8a.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeStabilizers_isSelfDualLat_std
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.isSelfDualLat_std
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:45:17.590249+00:00
-- url     : https://prove2.me/theorems/8a89557b-c049-542d-b8c1-8dbdbc525228
-- title:
--   Self Dual Lattice Stabilizers: is Self Dual Lat std
-- statement:
--   The Self Dual Lattice Stabilizers construction uses the is Self Dual Lat std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerLattices.lean#L123-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerLattices.lean#L123-L150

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.isSelfDualLat_std {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) :
    IsSelfDualLat σ (1 : Matrix (Fin M) (Fin M) E) (stdLat E M) := by sorry
