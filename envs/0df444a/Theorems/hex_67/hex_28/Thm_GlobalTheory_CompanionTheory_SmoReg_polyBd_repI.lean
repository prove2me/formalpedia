-- Prove2me | Theorems.hex_67.hex_28.Thm_GlobalTheory_CompanionTheory_SmoReg_polyBd_repI
-- name    : GlobalTheory.CompanionTheory.SmoReg.polyBd_repI
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:54:36.340191+00:00
-- url     : https://prove2.me/theorems/672894b6-7815-5446-a61c-29188dd459d4
-- title:
--   Smo Reg: poly Bd rep I
-- statement:
--   The Smo Reg construction uses the poly Bd rep I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RtMulApply.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RtMulApply.lean#L17-L20

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_57.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RtMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoReg
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.SmoReg.polyBd_repI [IsTotallyComplex E] : PolyBd (repI E a) := by sorry
