-- Prove2me | Theorems.hex_9a.hex_a2.Thm_GlobalTheory_T_symplectic_mem_closure_generators
-- name    : GlobalTheory.T.symplectic_mem_closure_generators
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:18.652533+00:00
-- url     : https://prove2.me/theorems/9aa25882-9ba8-5434-89b1-5b35c2cca19f
-- title:
--   T: symplectic mem closure generators
-- statement:
--   The T construction uses the symplectic mem closure generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticMemClosureGeneratorsStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticMemClosureGeneratorsStatement.lean#L10-L12

import Mathlib
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_e3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplectic_mem_closure_generators : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F),
  gᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g = Matrix.fromBlocks 0 1 (-1) 0 → g ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ) := by sorry
