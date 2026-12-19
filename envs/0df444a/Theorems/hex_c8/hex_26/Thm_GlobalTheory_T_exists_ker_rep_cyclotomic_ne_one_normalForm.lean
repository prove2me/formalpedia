-- Prove2me | Theorems.hex_c8.hex_26.Thm_GlobalTheory_T_exists_ker_rep_cyclotomic_ne_one_normalForm
-- name    : GlobalTheory.T.exists_ker_rep_cyclotomic_ne_one_normalForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T06:37:22.948231+00:00
-- url     : https://prove2.me/theorems/c826ae18-6324-5109-be07-9a23d25dde85
-- title:
--   T: exists ker rep cyclotomic ne one normal Form
-- statement:
--   The T construction uses the exists ker rep cyclotomic ne one normal Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalFormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalFormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalForm
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalFormStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ker_rep_cyclotomic_ne_one_normalForm : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∃ z ∈ W.ker, eps l z ≠ 1 := by sorry
