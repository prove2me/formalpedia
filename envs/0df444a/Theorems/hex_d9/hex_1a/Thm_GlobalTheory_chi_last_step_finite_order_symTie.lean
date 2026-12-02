-- Prove2me | Theorems.hex_d9.hex_1a.Thm_GlobalTheory_chi_last_step_finite_order_symTie
-- name    : GlobalTheory.chi_last_step_finite_order_symTie
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T14:12:30.896132+00:00
-- url     : https://prove2.me/theorems/d91ac00b-2ee7-5d0f-9cdd-4be9644a0182
-- title:
--   Global Theory: chi last step finite order sym Tie
-- statement:
--   The Global Theory construction uses the chi last step finite order sym Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChiLastStepFiniteOrderSymTie.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChiLastStepFiniteOrderSymTie.lean#L13-L29

import Mathlib
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLevHChiPowEqOneAndMemRange
import Definitions.hex_b2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardResidueFieldTotallyRealTypePrimeStatement
import Definitions.hex_2c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LamJMemRangeAndPowEqOne
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChiLastStepFiniteOrderSymTie
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.chi_last_step_finite_order_symTie : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : FormsTiedSym D u Ch chOf), (∀ i, (∃ ζ : D.what₂.LL, IsPrimitiveRoot ζ (D.host.g i)) ∧ ∃ ζ : D.what₂.LL, IsPrimitiveRoot ζ (D.host.g i - 1)) → ∃ n : ℕ, 0 < n ∧ ∀ x : (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U, (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi x : ℂˣ) : ℂ) ^ n = 1 ∧ ∃ r : D.what₂.LL, D.what₂.embLL r = (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi x : ℂˣ) : ℂ) := by sorry
