-- Prove2me | Theorems.hex_b6.hex_1d.Thm_GlobalTheory_BranchMultOne_rhoK_update_bVV
-- name    : GlobalTheory.BranchMultOne.rhoK_update_bVV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:44:43.524624+00:00
-- url     : https://prove2.me/theorems/b61db654-f8e7-5174-93c6-68dccb517459
-- title:
--   Branch Mult One: rho K update b VV
-- statement:
--   The Branch Mult One construction uses the rho K update b VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L91-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L91-L115

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BranchMultOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BranchMultOne.rhoK_update_bVV {n : ℕ} (lam : ι → DomWeight n) (τ₀ : ι) (g : GL (Fin n) ℂ) (j : VVIdx lam) :
    rhoK lam (Function.update 1 τ₀ g) (bVV ℂ lam j) =
      ∑ l, (bSq (lam τ₀)).repr (GlobalTheory.Branching.sqRep ℂ n (lam τ₀) g (bSq (lam τ₀) (j τ₀))) l •
        bVV ℂ lam (Function.update j τ₀ l) := by sorry
