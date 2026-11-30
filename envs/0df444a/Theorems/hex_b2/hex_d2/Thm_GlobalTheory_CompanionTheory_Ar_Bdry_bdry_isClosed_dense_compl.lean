-- Prove2me | Theorems.hex_b2.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Bdry_bdry_isClosed_dense_compl
-- name    : GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:01:10.382926+00:00
-- url     : https://prove2.me/theorems/b2d290ce-a02f-4f68-bc12-d78411cfd444
-- title:
--   Bdry: bdry is Closed dense compl
-- statement:
--   The Bdry construction uses the bdry is Closed dense compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionBoundaryClosedAndCodense.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionBoundaryClosedAndCodense.lean#L11-L43

import Mathlib
import Definitions.hex_60.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncBoundaryCoordinateChartStatement
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Bdry

theorem GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X)
    (hs : IsSection A L s) (hn : IsSNC A L s m W) : IsClosed (bdry s) ∧ Dense (bdry s)ᶜ := by sorry
