-- Prove2me | Theorems.hex_74.hex_1f.Thm_GlobalTheory_Mem_DivInhab_exists_frames_restrict
-- name    : GlobalTheory.Mem.DivInhab.exists_frames_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:57:39.573116+00:00
-- url     : https://prove2.me/theorems/741fabe3-fa75-53d7-90dd-248c0b335e2c
-- title:
--   Div Inhab: exists frames restrict
-- statement:
--   The Div Inhab construction uses the exists frames restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L143-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L143-L175

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V ι : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.Mem.DivInhab.exists_frames_restrict (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (U : Submodule K V) {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ K U) : ∃ Y : InfinitePlace K → Matrix κ κ ℂ, (∀ v, IsUnit (Y v).det) ∧
      ∀ v (x : U), Formalism.HermitianLatticesTheory.normAt c Y v x = Formalism.HermitianLatticesTheory.normAt b X v (x : V) := by sorry
