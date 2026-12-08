-- Prove2me | Theorems.hex_64.hex_59.Thm_GlobalTheory_IwaPlace_SdComap_exists_common_natCast_mul_mem_intAt
-- name    : GlobalTheory.IwaPlace.SdComap.exists_common_natCast_mul_mem_intAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:11:54.949153+00:00
-- url     : https://prove2.me/theorems/6459cb03-18c2-5c74-910c-f565d6090c1d
-- title:
--   Sd Comap: exists common nat Cast mul mem int At
-- statement:
--   The Sd Comap construction uses the exists common nat Cast mul mem int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L136-L142

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SdComap
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem GlobalTheory.IwaPlace.SdComap.exists_common_natCast_mul_mem_intAt {P : Pl D → Prop} {ι : Type} [Fintype ι] (a : ι → AE D)
    (ha : ∀ i, a i ∈ idAt D P) : ∃ K : ℕ, 0 < K ∧ ∀ i, (K : AE D) * a i ∈ intAt D P := by sorry
