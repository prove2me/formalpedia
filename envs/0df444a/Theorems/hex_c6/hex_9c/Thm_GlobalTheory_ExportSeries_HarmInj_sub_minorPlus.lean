-- Prove2me | Theorems.hex_c6.hex_9c.Thm_GlobalTheory_ExportSeries_HarmInj_sub_minorPlus
-- name    : GlobalTheory.ExportSeries.HarmInj.sub_minorPlus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:47:51.075424+00:00
-- url     : https://prove2.me/theorems/c69c6492-4fb4-5663-adbf-1447c2739904
-- title:
--   Harm Inj: sub minor Plus
-- statement:
--   The Harm Inj construction uses the sub minor Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L51-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L51-L88

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.ExportSeries.HarmInj.sub_minorPlus {D : D7} {m n : ℕ} (ε : D.what₂.Tau → Fin m → Bool) (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (τ : D.what₂.Tau) (p s : ℕ) (hsn : s ≤ n) (hp : p ≤ m) (hs : s ≤ p)
    (hε : ∀ a, ε τ a = decide ((a : ℕ) < p))
    (hk : ∀ a b, k τ a b ≠ 0 → ((b : ℕ) < p → a ≤ b) ∧ (p ≤ (b : ℕ) → b ≤ a))
    (hu : IsUnit (u τ) ∧ GlobalTheory.Dec.IsLo (u τ)) :
    fsub ε k u (minorPlus τ s : PolF D m n) =
      (∏ a ∈ Finset.range s, (dg (k τ) a * (dg (u τ) a)⁻¹)) • (minorPlus τ s : PolF D m n) := by sorry
