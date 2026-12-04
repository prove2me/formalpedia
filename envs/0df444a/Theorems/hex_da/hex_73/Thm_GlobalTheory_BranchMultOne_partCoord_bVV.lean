-- Prove2me | Theorems.hex_da.hex_73.Thm_GlobalTheory_BranchMultOne_partCoord_bVV
-- name    : GlobalTheory.BranchMultOne.partCoord_bVV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:45:47.49577+00:00
-- url     : https://prove2.me/theorems/da7302d7-ff71-5e92-87f3-b851be96aa1f
-- title:
--   Branch Mult One: part Coord b VV
-- statement:
--   The Branch Mult One construction uses the part Coord b VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L59-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L59-L83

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

theorem GlobalTheory.BranchMultOne.partCoord_bVV {n : ℕ} (lam : ι → DomWeight n) (τ₀ : ι) (j j' : VVIdx lam) :
    partCoord lam τ₀ j (bVV ℂ lam j') = if (∀ τ, τ ≠ τ₀ → j' τ = j τ) then bSq (lam τ₀) (j' τ₀) else 0 := by sorry
