-- Prove2me | Theorems.hex_54.hex_81.Thm_GlobalTheory_CompanionTheory_TyFin_Mirrors_cuspIso_of_iso
-- name    : GlobalTheory.CompanionTheory.TyFin.Mirrors.cuspIso_of_iso
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:10:05.733108+00:00
-- url     : https://prove2.me/theorems/54816522-0904-4646-bb29-d6e01d56c03d
-- title:
--   Mirrors: cusp Iso of iso
-- statement:
--   The Mirrors construction uses the cusp Iso of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirrorPartitions.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirrorPartitions.lean#L31-L33

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_6d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerProductCuspidalIso
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsomorphismProperties
import Definitions.hex_27.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Simple
import Definitions.hex_7f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Transp
import Definitions.hex_5f.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_ExistsNeZeroTensor
import Definitions.hex_26.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirrorPartitions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin PI.GreenLabelSurjWork
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.Mirrors
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {C : LabelConv K}
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

theorem GlobalTheory.CompanionTheory.TyFin.Mirrors.cuspIso_of_iso {lam lam' : FDRep ℂ (GL α K)} (h : Nonempty (lam ≅ lam')) :
    CuspIso K lam lam' := by sorry
