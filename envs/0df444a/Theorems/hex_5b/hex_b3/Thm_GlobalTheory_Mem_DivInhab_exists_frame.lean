-- Prove2me | Theorems.hex_5b.hex_b3.Thm_GlobalTheory_Mem_DivInhab_exists_frame
-- name    : GlobalTheory.Mem.DivInhab.exists_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:54:49.787838+00:00
-- url     : https://prove2.me/theorems/5bb3ec37-3e63-4ba2-b634-2e0f1f110a88
-- title:
--   Div Inhab: exists frame
-- statement:
--   The Div Inhab construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L117-L126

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
open scoped MatrixOrder

theorem GlobalTheory.Mem.DivInhab.exists_frame {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (hA : A.PosDef) :
    ∃ Y : Matrix κ κ ℂ, IsUnit Y.det ∧ (Y⁻¹)ᴴ * Y⁻¹ = A := by sorry
