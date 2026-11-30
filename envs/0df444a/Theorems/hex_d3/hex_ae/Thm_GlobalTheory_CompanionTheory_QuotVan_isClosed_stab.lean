-- Prove2me | Theorems.hex_d3.hex_ae.Thm_GlobalTheory_CompanionTheory_QuotVan_isClosed_stab
-- name    : GlobalTheory.CompanionTheory.QuotVan.isClosed_stab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:27.140219+00:00
-- url     : https://prove2.me/theorems/d3aec1cf-5fda-58c9-be92-a7203c344f56
-- title:
--   Quot Van: is Closed stab
-- statement:
--   The Quot Van construction uses the is Closed stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L69-L81

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Theorems.hex_20.hex_68.Thm_GlobalTheory_Tw_PFlag_isClosed_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.QuotVan.isClosed_stab (A : Submodule ℂ (Fin n → ℂ)) : IsClosed {g : GL (Fin n) ℂ | img g A = A} := by sorry
