-- Prove2me | Theorems.hex_69.hex_98.Thm_GlobalTheory_ExportSeries_HarmInj_aeval_delta_unitri
-- name    : GlobalTheory.ExportSeries.HarmInj.aeval_delta_unitri
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:36.346094+00:00
-- url     : https://prove2.me/theorems/69982f77-7a46-59fc-b7bb-3e2df1d9e272
-- title:
--   Harm Inj: aeval delta unitri
-- statement:
--   The Harm Inj construction uses the aeval delta unitri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L297-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L297-L306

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

theorem GlobalTheory.ExportSeries.HarmInj.aeval_delta_unitri : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (u : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) → (∀ τ (a b : Fin n), b < a → (u τ).val a b = 0) → (∀ τ a, (u τ).val a a = 1) → MvPolynomial.aeval (fockPt w.p u⁻¹) (w.delta m) = MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) ∧ MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) ≠ 0 := by sorry
