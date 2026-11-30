-- Prove2me | Theorems.hex_55.hex_11.Thm_GlobalTheory_Eis_Conv_bdd_matrix
-- name    : GlobalTheory.Eis.Conv.bdd_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:13:55.254714+00:00
-- url     : https://prove2.me/theorems/55115ff9-2e08-556f-a74e-d9bbe37fa8fb
-- title:
--   Conv: bdd matrix
-- statement:
--   The Conv construction uses the bdd matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L139-L141

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.Eis.Conv.bdd_matrix {m n : Type} {f : Q → Matrix m n X} {K : Set X} (hK : IsCompact K) (h : ∀ q i j, f q i j ∈ K) :
    Bdd f := by sorry
