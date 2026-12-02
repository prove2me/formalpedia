-- Prove2me | Theorems.hex_d1.hex_3a.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locFlag
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.locFlag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:13.384503+00:00
-- url     : https://prove2.me/theorems/d13a36cb-f536-5456-8c23-9b476e4c78a3
-- title:
--   Loc Flag Pf: loc Flag
-- statement:
--   The Loc Flag Pf construction uses the loc Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L270-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L270-L282

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf

theorem GlobalTheory.CompanionTheory.LocFlagPf.locFlag : LocFlag := by sorry
