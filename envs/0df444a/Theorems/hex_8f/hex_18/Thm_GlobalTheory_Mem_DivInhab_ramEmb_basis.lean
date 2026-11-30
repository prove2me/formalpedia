-- Prove2me | Theorems.hex_8f.hex_18.Thm_GlobalTheory_Mem_DivInhab_ramEmb_basis
-- name    : GlobalTheory.Mem.DivInhab.ramEmb_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:39.338065+00:00
-- url     : https://prove2.me/theorems/8f184946-ba7e-5fe8-92ea-831994b2ed97
-- title:
--   Div Inhab: ram Emb basis
-- statement:
--   The Div Inhab construction uses the ram Emb basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L261-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L261-L278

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
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)

theorem GlobalTheory.Mem.DivInhab.ramEmb_basis {κ : Type} [Fintype κ] (c : Module.Basis κ LL M.ramSub) :
    LinearIndependent ℂ (fun i => ramEmb M (c i)) ∧ Submodule.span ℂ (Set.range fun i => ramEmb M (c i)) = ⊤ := by sorry
