-- Prove2me | Theorems.hex_7d.hex_31.Thm_GlobalTheory_ExportSeries_HarmInj_eq_zero_of_triangular
-- name    : GlobalTheory.ExportSeries.HarmInj.eq_zero_of_triangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:57:39.139152+00:00
-- url     : https://prove2.me/theorems/7d3185e3-339a-591b-a1ee-69296f81eac2
-- title:
--   Harm Inj: eq zero of triangular
-- statement:
--   The Harm Inj construction uses the eq zero of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L392-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L392-L440

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.ExportSeries.HarmInj.eq_zero_of_triangular : ∀ (D : D7) (m n : ℕ) (p : D.what₂.Tau → ℕ) (ξ : PolF D m n →ₗ[ℂ] ℂ) (P : PolF D m n), (∀ u l : GLR D n, (∀ τ (a b : Fin n), b < a → (u τ).val a b = 0) → (∀ τ a, (u τ).val a a = 1) → (∀ τ (a b : Fin n), a < b → (l τ).val a b = 0) → ξ (fockSubst p (u * l) P) = 0) → ∀ g : GLR D n, ξ (fockSubst p g P) = 0 := by sorry
