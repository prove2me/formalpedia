-- Prove2me | Theorems.hex_cb.hex_39.Thm_GlobalTheory_CompanionTheory_WedgeSupport_nF_ne_zero_of_left_inv
-- name    : GlobalTheory.CompanionTheory.WedgeSupport.nF_ne_zero_of_left_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:31:13.270225+00:00
-- url     : https://prove2.me/theorems/cb39a34a-982b-555d-a88a-5295928595a4
-- title:
--   Wedge Support: n F ne zero of left inv
-- statement:
--   The Wedge Support construction uses the n F ne zero of left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L33-L38

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeSupport

theorem GlobalTheory.CompanionTheory.WedgeSupport.nF_ne_zero_of_left_inv (hF : MulF) {K ι κ : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ K} {Y : Matrix κ ι K} (h : Y * A = 1) : nF A ≠ 0 := by sorry
