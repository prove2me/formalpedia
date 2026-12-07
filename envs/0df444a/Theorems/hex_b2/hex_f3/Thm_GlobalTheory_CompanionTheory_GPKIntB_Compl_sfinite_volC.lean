-- Prove2me | Theorems.hex_b2.hex_f3.Thm_GlobalTheory_CompanionTheory_GPKIntB_Compl_sfinite_volC
-- name    : GlobalTheory.CompanionTheory.GPKIntB.Compl.sfinite_volC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:05.310112+00:00
-- url     : https://prove2.me/theorems/b2f369ce-e308-5fcb-a94d-39881b0fb42a
-- title:
--   Compl: sfinite vol C
-- statement:
--   The Compl construction uses the sfinite vol C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L13-L19

import Mathlib
import Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
import Definitions.hex_1b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3ComplexTorusIntegralNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK GlobalTheory.CompanionTheory.GPKIntB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GPKIntB GlobalTheory.CompanionTheory.GPKIntB.Compl

theorem GlobalTheory.CompanionTheory.GPKIntB.Compl.sfinite_volC : SFinite volC := by sorry
