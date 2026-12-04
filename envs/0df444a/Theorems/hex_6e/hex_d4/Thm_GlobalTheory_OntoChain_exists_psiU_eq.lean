-- Prove2me | Theorems.hex_6e.hex_d4.Thm_GlobalTheory_OntoChain_exists_psiU_eq
-- name    : GlobalTheory.OntoChain.exists_psiU_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:43.916989+00:00
-- url     : https://prove2.me/theorems/6ed4cd53-37d6-539e-a401-7b038177f9c7
-- title:
--   Onto Chain: exists psi U eq
-- statement:
--   The Onto Chain construction uses the exists psi U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LiftWeightComplexPointEqTwist.lean#L215-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LiftWeightComplexPointEqTwist.lean#L215-L229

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
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {kf : ι → Type}
  [∀ v, Field (kf v)] [∀ v, Fintype (kf v)] {n : ℕ}
omit [NumberField K]

theorem GlobalTheory.OntoChain.exists_psiU_eq (hn : 0 < n) (v : ι) (a : kf v) :
    ∃ u ∈ Subgroup.pi Set.univ (fun v => uniSub (kf v) n),
      (∀ w, supd (((u w : mirabSub (kf w) n) : GL (Fin (n + 1)) (kf w)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (kf w)) =
        Pi.single (M := kf) v a w) ∧
      ∀ χ : ∀ v, AddChar (kf v) (𝓞 K), psiU kf n χ (fun v => mirabSub (kf v) n) u = χ v a := by sorry
