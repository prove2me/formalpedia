-- Prove2me | Theorems.hex_b6.hex_f8.Thm_GlobalTheory_T_levi_restriction_smooth
-- name    : GlobalTheory.T.levi_restriction_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:54.269869+00:00
-- url     : https://prove2.me/theorems/b6f8e7d7-1013-5a38-8cfd-45e39c01e3ad
-- title:
--   T: levi restriction smooth
-- statement:
--   The T construction uses the levi restriction smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRestrictionSmoothStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRestrictionSmoothStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRestrictionSmooth
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_7b.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRestrictionSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_restriction_smooth : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (F : GA E (r + s) → ℂ), F ∈ Sm E (r + s) → (fun m : GA E r => F (lev (Ad E) r s (m, 1))) ∈ Sm E r := by sorry
