-- Prove2me | Theorems.hex_cd.hex_d3.Thm_GlobalTheory_CompanionTheory_Dblock_SzFinProof_szFin
-- name    : GlobalTheory.CompanionTheory.Dblock.SzFinProof.szFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:12.28587+00:00
-- url     : https://prove2.me/theorems/cdd3c06d-3433-53d1-997d-e37d67c30e8d
-- title:
--   Sz Fin Proof: sz Fin
-- statement:
--   The Sz Fin Proof construction uses the sz Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeFinitePlaces.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeFinitePlaces.lean#L19-L29

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.SzFinProof

theorem GlobalTheory.CompanionTheory.Dblock.SzFinProof.szFin : SzFin := by sorry
