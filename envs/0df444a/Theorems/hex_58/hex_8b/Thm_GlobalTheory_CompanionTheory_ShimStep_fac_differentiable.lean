-- Prove2me | Theorems.hex_58.hex_8b.Thm_GlobalTheory_CompanionTheory_ShimStep_fac_differentiable
-- name    : GlobalTheory.CompanionTheory.ShimStep.fac_differentiable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:22.948012+00:00
-- url     : https://prove2.me/theorems/588b80f0-9315-53bd-9915-a933bfda2558
-- title:
--   Shim Step: fac differentiable
-- statement:
--   The Shim Step construction uses the fac differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L83-L91

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.fac_differentiable (k ν : ℕ) : Differentiable ℂ (fac k ν) := by sorry
