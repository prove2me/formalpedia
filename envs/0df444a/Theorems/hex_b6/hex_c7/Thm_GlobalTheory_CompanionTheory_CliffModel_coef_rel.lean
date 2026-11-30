-- Prove2me | Theorems.hex_b6.hex_c7.Thm_GlobalTheory_CompanionTheory_CliffModel_coef_rel
-- name    : GlobalTheory.CompanionTheory.CliffModel.coef_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:11:41.559187+00:00
-- url     : https://prove2.me/theorems/b6c74e9e-6029-568f-ba34-4b346ca9fbf9
-- title:
--   Cliff Model: coef rel
-- statement:
--   The Cliff Model construction uses the coef rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L162-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L162-L191

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_4d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffModel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.CliffModel.coef_rel {n : ℕ} {s : ℂ} (hs : s * s = 2) (a b d e : Fin n) :
    (if modeOf a b = modeOf d e then coefA s a b * coefC s d e + coefC s a b * coefA s d e else 0) =
      if a = e ∧ b = d then 2 else 0 := by sorry
