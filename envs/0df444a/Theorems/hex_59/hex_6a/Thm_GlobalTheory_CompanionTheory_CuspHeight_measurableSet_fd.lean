-- Prove2me | Theorems.hex_59.hex_6a.Thm_GlobalTheory_CompanionTheory_CuspHeight_measurableSet_fd
-- name    : GlobalTheory.CompanionTheory.CuspHeight.measurableSet_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:53.685022+00:00
-- url     : https://prove2.me/theorems/596a7d18-015b-5596-92bb-c29e6c23c9eb
-- title:
--   Cusp Height: measurable Set fd
-- statement:
--   The Cusp Height construction uses the measurable Set fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L58-L63

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight

theorem GlobalTheory.CompanionTheory.CuspHeight.measurableSet_fd : MeasurableSet (𝒟 : Set ℍ) := by sorry
