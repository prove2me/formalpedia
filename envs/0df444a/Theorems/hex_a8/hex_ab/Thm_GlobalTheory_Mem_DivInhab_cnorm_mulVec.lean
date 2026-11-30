-- Prove2me | Theorems.hex_a8.hex_ab.Thm_GlobalTheory_Mem_DivInhab_cnorm_mulVec
-- name    : GlobalTheory.Mem.DivInhab.cnorm_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:32.764015+00:00
-- url     : https://prove2.me/theorems/a8ab79b4-ebd9-5810-8b26-bbd8c1121a99
-- title:
--   Div Inhab: cnorm mul Vec
-- statement:
--   The Div Inhab construction uses the cnorm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L128-L134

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

theorem GlobalTheory.Mem.DivInhab.cnorm_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (y : κ → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (M *ᵥ y) = Real.sqrt (star y ⬝ᵥ ((Mᴴ * M) *ᵥ y)).re := by sorry
