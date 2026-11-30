-- Prove2me | Theorems.hex_60.hex_c7.Thm_GlobalTheory_ValCount_vord_irreducible
-- name    : GlobalTheory.ValCount.vord_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:29:08.716846+00:00
-- url     : https://prove2.me/theorems/60c760d0-24b7-4217-8f66-a6380701f447
-- title:
--   Val Count: vord irreducible
-- statement:
--   The Val Count construction uses the vord irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L87-L90

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.ValCount.vord_irreducible (V : ValuationSubring L) [IsDiscreteValuationRing V] {a : V} (ha : Irreducible a) :
    vord V (a : L) = 1 := by sorry
