-- Prove2me | Theorems.hex_63.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_PB_NefPolProof_exists_ne_zero_of_relevant
-- name    : GlobalTheory.CompanionTheory.Ar.PB.NefPolProof.exists_ne_zero_of_relevant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:41:01.305117+00:00
-- url     : https://prove2.me/theorems/63f0a3b8-9773-5f73-b20a-e4d31977865f
-- title:
--   Nef Pol Proof: exists ne zero of relevant
-- statement:
--   The Nef Pol Proof construction uses the exists ne zero of relevant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NefPolarization.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NefPolarization.lean#L12-L20

import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_e6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticVarietyGenericFibreProjectiveStatement
import Definitions.hex_e3.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericIntersectionEqualsPointsIntegralStatement
import Definitions.hex_b7.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePshStatement
import Definitions.hex_d4.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLatticeShiftNonzeroStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_27.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.NefPolProof

theorem GlobalTheory.CompanionTheory.Ar.PB.NefPolProof.exists_ne_zero_of_relevant {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (h : IsRelevant (mCoordIdeal y)) :
    ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry
