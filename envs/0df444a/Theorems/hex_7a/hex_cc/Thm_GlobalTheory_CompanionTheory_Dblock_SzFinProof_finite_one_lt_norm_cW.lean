-- Prove2me | Theorems.hex_7a.hex_cc.Thm_GlobalTheory_CompanionTheory_Dblock_SzFinProof_finite_one_lt_norm_cW
-- name    : GlobalTheory.CompanionTheory.Dblock.SzFinProof.finite_one_lt_norm_cW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:32.273689+00:00
-- url     : https://prove2.me/theorems/7acc6819-5199-566f-9360-605a2bd48a3e
-- title:
--   Sz Fin Proof: finite one lt norm c W
-- statement:
--   The Sz Fin Proof construction uses the finite one lt norm c W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeFinitePlaces.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeFinitePlaces.lean#L8-L17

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

theorem GlobalTheory.CompanionTheory.Dblock.SzFinProof.finite_one_lt_norm_cW {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (a : Ad E) :
    {w : HeightOneSpectrum (𝓞 E) | 1 < ‖cW w a‖}.Finite := by sorry
