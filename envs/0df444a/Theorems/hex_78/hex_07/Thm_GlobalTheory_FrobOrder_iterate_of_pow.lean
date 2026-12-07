-- Prove2me | Theorems.hex_78.hex_07.Thm_GlobalTheory_FrobOrder_iterate_of_pow
-- name    : GlobalTheory.FrobOrder.iterate_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:44:47.206582+00:00
-- url     : https://prove2.me/theorems/780797f9-f8de-5ed7-bebd-95295e3ace44
-- title:
--   Frob Order: iterate of pow
-- statement:
--   The Frob Order construction uses the iterate of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusOrderOnMaxUnramified.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusOrderOnMaxUnramified.lean#L16-L20

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKReal GlobalTheory.AinfK
open GlobalTheory GlobalTheory.FrobOrder

theorem GlobalTheory.FrobOrder.iterate_of_pow {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (x : E) (l : ℕ)
    (h : σ x = x ^ l) (j : ℕ) : (⇑σ)^[j] x = x ^ l ^ j := by sorry
