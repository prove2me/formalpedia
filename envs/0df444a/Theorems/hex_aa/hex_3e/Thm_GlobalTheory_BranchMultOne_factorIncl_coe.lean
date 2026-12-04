-- Prove2me | Theorems.hex_aa.hex_3e.Thm_GlobalTheory_BranchMultOne_factorIncl_coe
-- name    : GlobalTheory.BranchMultOne.factorIncl_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:43:53.401581+00:00
-- url     : https://prove2.me/theorems/aa3efd46-e0ee-5a7d-a7c4-ee9409fd60ea
-- title:
--   Branch Mult One: factor Incl coe
-- statement:
--   The Branch Mult One construction uses the factor Incl coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L147-L149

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

theorem GlobalTheory.BranchMultOne.factorIncl_coe {n : ℕ} (lam : ι → DomWeight n) (τ₀ : ι) (i : VVIdx lam) (x : nablaSq ℂ n (lam τ₀)) :
    (factorIncl lam τ₀ i x : Pol ℂ ι n) = ten (Function.update (fun τ => ssB ℂ (lam τ).natW (i τ)) τ₀ (x : MvPolynomial (Fin n × Fin n) ℂ)) := by sorry
