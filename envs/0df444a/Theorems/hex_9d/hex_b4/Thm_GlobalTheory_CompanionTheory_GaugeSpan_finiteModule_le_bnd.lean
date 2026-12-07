-- Prove2me | Theorems.hex_9d.hex_b4.Thm_GlobalTheory_CompanionTheory_GaugeSpan_finiteModule_le_bnd
-- name    : GlobalTheory.CompanionTheory.GaugeSpan.finiteModule_le_bnd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:53.719813+00:00
-- url     : https://prove2.me/theorems/9db4f1c7-9374-5146-8da9-64e55f764d67
-- title:
--   Gauge Span: finite Module le bnd
-- statement:
--   The Gauge Span construction uses the finite Module le bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L47-L53

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP

theorem GlobalTheory.CompanionTheory.GaugeSpan.finiteModule_le_bnd (a : IdeleGroup ℚ) : IdeleGroup.finiteModule a ≤ bnd (a : 𝔸[ℚ]).2 := by sorry
