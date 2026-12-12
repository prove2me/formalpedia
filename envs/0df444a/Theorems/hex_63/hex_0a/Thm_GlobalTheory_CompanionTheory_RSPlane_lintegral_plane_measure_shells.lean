-- Prove2me | Theorems.hex_63.hex_0a.Thm_GlobalTheory_CompanionTheory_RSPlane_lintegral_plane_measure_shells
-- name    : GlobalTheory.CompanionTheory.RSPlane.lintegral_plane_measure_shells
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:55:27.499237+00:00
-- url     : https://prove2.me/theorems/630ab1f1-9832-5f83-b38a-f814f5659716
-- title:
--   RSPlane: lintegral plane measure shells
-- statement:
--   The RSPlane construction uses the lintegral plane measure shells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L312-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L312-L318

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

theorem GlobalTheory.CompanionTheory.RSPlane.lintegral_plane_measure_shells {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) (m : Measure (integralGL F 2))
    [m.IsHaarMeasure] [IsProbabilityMeasure m] {f : (Fin 2 → F) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂Ad3.R.m2 ψ =
      ∑' n, avg m f ![0, (tt F n : F)] * ((cc F * uu F n ^ 2 : ℝ≥0) : ℝ≥0∞) := by sorry
