-- Prove2me | Theorems.hex_aa.hex_3c.Thm_GlobalTheory_CompanionTheory_HeckeEig_hsum_succ
-- name    : GlobalTheory.CompanionTheory.HeckeEig.hsum_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:56.560981+00:00
-- url     : https://prove2.me/theorems/aa3cdbad-843e-5d37-9e29-8afe52cef56c
-- title:
--   Hecke Eig: hsum succ
-- statement:
--   The Hecke Eig construction uses the hsum succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HsumSucc.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HsumSucc.lean#L7-L17

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_5b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApplyMulOfCoprime
import Definitions.hex_d0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HsumSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeEig

theorem GlobalTheory.CompanionTheory.HeckeEig.hsum_succ (α β : ℂ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1 + 1), α ^ i * β ^ (j + 1 - i) =
      α ^ (j + 1) + β * ∑ i ∈ Finset.range (j + 1), α ^ i * β ^ (j - i) := by sorry
