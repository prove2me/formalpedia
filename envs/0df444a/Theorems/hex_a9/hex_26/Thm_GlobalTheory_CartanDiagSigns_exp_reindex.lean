-- Prove2me | Theorems.hex_a9.hex_26.Thm_GlobalTheory_CartanDiagSigns_exp_reindex
-- name    : GlobalTheory.CartanDiagSigns.exp_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:29.975006+00:00
-- url     : https://prove2.me/theorems/a9262ca5-9465-55dd-9456-7dd77f850c27
-- title:
--   Cartan Diag Signs: exp reindex
-- statement:
--   The Cartan Diag Signs construction uses the exp reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L8-L24

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CartanDiagSigns

theorem GlobalTheory.CartanDiagSigns.exp_reindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by sorry
