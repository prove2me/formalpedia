-- Prove2me | Theorems.hex_75.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeLevel_isSelfDualLat_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.isSelfDualLat_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:51.335306+00:00
-- url     : https://prove2.me/theorems/75f84087-9df1-5d64-b77f-57ba576ed9aa
-- title:
--   Self Dual Lattice Level: is Self Dual Lat iff
-- statement:
--   The Self Dual Lattice Level construction uses the is Self Dual Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeLevel.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeLevel.lean#L11-L14

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_c8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.isSelfDualLat_iff {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]
    (σ : E →+* E) (J : Matrix n n E) (N : Submodule (𝓞 E) (n → E)) :
    SelfDualStabiliserIndex.IsSelfDualLat σ J N ↔ SelfDualLatticeIndex.IsSelfDualLat σ J N := by sorry
