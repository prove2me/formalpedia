-- Prove2me | Theorems.hex_66.hex_15.Thm_P2M_GlobalTheory_GLp_Supp_mapsToProd_of_jac__da801fc01d7a
-- name    : P2M_GlobalTheory_GLp_Supp_mapsToProd_of_jac__da801fc01d7a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:07.43494+00:00
-- url     : https://prove2.me/theorems/66155869-2c6d-52a5-a579-7e6e776ead81
-- title:
--   P2 M Global Theory GLp Supp maps To Prod of jac  da801fc01d7a: P2 M Global Theory GLp Supp maps To Prod of jac  da801fc01d7a
-- statement:
--   The P2 M Global Theory GLp Supp maps To Prod of jac  da801fc01d7a construction uses the P2 M Global Theory GLp Supp maps To Prod of jac  da801fc01d7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationUnitsMapEqOne.lean#L29-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationUnitsMapEqOne.lean#L29-L93

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Supp
open GlobalTheory.SmGL GlobalTheory.PRep ValuativeRel

theorem P2M_GlobalTheory_GLp_Supp_mapsToProd_of_jac__da801fc01d7a : ∀ (g : ℕ) [Fact g.Prime] (a b n : ℕ) (h : a + b = n) (V W W' : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W)
    (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W')
    (φ : (GlobalTheory.SmGL.jac₂ (GlobalTheory.SmGL.stdSum h) π).IntertwiningMap (GlobalTheory.SmGL.extTensor σ ρ)), φ ≠ 0 →
    Supp.MapsToProd π σ ρ := by sorry

alias «GlobalTheory».«GLp».«Supp».«mapsToProd_of_jac₂» := P2M_GlobalTheory_GLp_Supp_mapsToProd_of_jac__da801fc01d7a
