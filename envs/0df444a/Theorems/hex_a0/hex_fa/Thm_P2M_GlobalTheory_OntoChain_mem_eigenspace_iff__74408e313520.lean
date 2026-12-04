-- Prove2me | Theorems.hex_a0.hex_fa.Thm_P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520
-- name    : P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:59.033799+00:00
-- url     : https://prove2.me/theorems/a0fac2f4-c088-5897-8e9e-ec18f3ebd93d
-- title:
--   P2 M Global Theory Onto Chain mem eigenspace iff  74408e313520: P2 M Global Theory Onto Chain mem eigenspace iff  74408e313520
-- statement:
--   The P2 M Global Theory Onto Chain mem eigenspace iff  74408e313520 construction uses the P2 M Global Theory Onto Chain mem eigenspace iff  74408e313520 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LiftWeightComplexPointEqTwist.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LiftWeightComplexPointEqTwist.lean#L65-L74

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL] {n : ℕ}
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G] (A : Arith.FormsL LL Ks (Fin n → LL) W G)
omit [Fintype G]

theorem P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520 (J : Subgroup G) (lam : J →* LLˣ) (x : Fin n → LL) :
    x ∈ A.typeP J lam ↔ ∀ p : J, twRep A p x = ((lam p : LLˣ) : LL) • x := by sorry

alias «GlobalTheory».«OntoChain».«mem_eigenspace_iff₂» := P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520
