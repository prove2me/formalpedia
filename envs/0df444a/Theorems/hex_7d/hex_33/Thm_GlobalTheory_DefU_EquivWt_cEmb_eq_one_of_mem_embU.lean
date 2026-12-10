-- Prove2me | Theorems.hex_7d.hex_33.Thm_GlobalTheory_DefU_EquivWt_cEmb_eq_one_of_mem_embU
-- name    : GlobalTheory.DefU.EquivWt.cEmb_eq_one_of_mem_embU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:18:14.615732+00:00
-- url     : https://prove2.me/theorems/7d336105-be66-517f-9cc0-1ff78cae71f2
-- title:
--   Equiv Wt: c Emb eq one of mem emb U
-- statement:
--   The Equiv Wt construction uses the c Emb eq one of mem emb U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepWeightEmbedding.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepWeightEmbedding.lean#L16-L22

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversalStatement
import Definitions.hex_db.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepWeightEmbedding
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.EquivWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefU.EquivWt.cEmb_eq_one_of_mem_embU {τ τ' : E →+* ℂ} (h : InfinitePlace.mk τ' ≠ InfinitePlace.mk τ) {x : UA E n}
    (hx : x ∈ embU n τ) : cEmb τ' x = 1 := by sorry
