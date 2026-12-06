-- Prove2me | Theorems.hex_8b.hex_7e.Thm_GlobalTheory_SympGen_mem_closure_of_lower
-- name    : GlobalTheory.SympGen.mem_closure_of_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:26:32.440825+00:00
-- url     : https://prove2.me/theorems/8b7e06c8-5afd-5a7f-9d70-3071f389c1e4
-- title:
--   Symp Gen: mem closure of lower
-- statement:
--   The Symp Gen construction uses the mem closure of lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticMemClosureGenerators.lean#L79-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticMemClosureGenerators.lean#L79-L105

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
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
open GlobalTheory GlobalTheory.SympGen
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.SympGen.mem_closure_of_lower {k : Matrix (κ ⊕ κ) (κ ⊕ κ) F} (hk : Sp k) (h12 : k.toBlocks₁₂ = 0) :
    k ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ) := by sorry
