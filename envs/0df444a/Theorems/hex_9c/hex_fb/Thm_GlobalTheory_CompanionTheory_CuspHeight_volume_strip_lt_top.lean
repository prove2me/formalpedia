-- Prove2me | Theorems.hex_9c.hex_fb.Thm_GlobalTheory_CompanionTheory_CuspHeight_volume_strip_lt_top
-- name    : GlobalTheory.CompanionTheory.CuspHeight.volume_strip_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:43.833479+00:00
-- url     : https://prove2.me/theorems/9cfba95d-18a5-5de1-ac6f-4d3d17feb94c
-- title:
--   Cusp Height: volume strip lt top
-- statement:
--   The Cusp Height construction uses the volume strip lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L11-L47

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

theorem GlobalTheory.CompanionTheory.CuspHeight.volume_strip_lt_top : volume {z : ℍ | |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im} < ⊤ := by sorry
