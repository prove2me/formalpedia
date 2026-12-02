-- Prove2me | Theorems.hex_4c.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Corr_add_sup
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Corr.add_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:34:30.884746+00:00
-- url     : https://prove2.me/theorems/4c745be0-aded-51d4-9e75-8ffdf2ce8726
-- title:
--   Corr: add sup
-- statement:
--   The Corr construction uses the add sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEigenFramePlurisubharmonic.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEigenFramePlurisubharmonic.lean#L81-L88

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_1a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntries
import Definitions.hex_8a.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonicStatement
import Definitions.hex_df.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspSubmodulesLocallyFiniteStatement
import Definitions.hex_df.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Corr
open ReciprocityTheory.AnForm.A (IsPsh)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Corr.add_sup {ι : Type} [Fintype ι] [Nonempty ι] (a : ℝ) (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j => a + f j) = a + Finset.univ.sup' Finset.univ_nonempty f := by sorry
