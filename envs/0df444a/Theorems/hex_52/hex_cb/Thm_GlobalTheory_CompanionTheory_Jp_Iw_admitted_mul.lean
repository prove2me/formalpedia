-- Prove2me | Theorems.hex_52.hex_cb.Thm_GlobalTheory_CompanionTheory_Jp_Iw_admitted_mul
-- name    : GlobalTheory.CompanionTheory.Jp.Iw.admitted.mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:24.251857+00:00
-- url     : https://prove2.me/theorems/52cb0bb0-c877-564c-a51e-4adcbb4be86c
-- title:
--   admitted: mul
-- statement:
--   The admitted construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionStatement.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionStatement.lean#L21-L25

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_18.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Iw
variable {O L ι : Type} [CommRing O] [Field L] [Algebra O L] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.Jp.Iw.admitted.mul {T : Finset ι} {k k' : GL ι L} (h : admitted O T k) (h' : admitted O T k') : admitted O T (k * k') := by sorry
