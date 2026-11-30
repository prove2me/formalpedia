-- Prove2me | Theorems.hex_78.hex_31.Thm_GlobalTheory_FreeCoh_tmul_one_eq_zero
-- name    : GlobalTheory.FreeCoh.tmul_one_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:41:11.862183+00:00
-- url     : https://prove2.me/theorems/78317c80-b044-5000-8a24-7caa040b5fee
-- title:
--   Free Coh: tmul one eq zero
-- statement:
--   The Free Coh construction uses the tmul one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulEqZero.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulEqZero.lean#L41-L47

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {O : Type} [CommRing O] {lam : O}

theorem GlobalTheory.FreeCoh.tmul_one_eq_zero {N : Type} [AddCommGroup N] [Module O N] (n : N) :
    n ⊗ₜ[O] (1 : O ⧸ Ideal.span {lam}) = 0 ↔ ∃ y, n = lam • y := by sorry
