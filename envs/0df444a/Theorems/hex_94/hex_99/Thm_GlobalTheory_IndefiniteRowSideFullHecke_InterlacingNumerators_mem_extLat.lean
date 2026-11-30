-- Prove2me | Theorems.hex_94.hex_99.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingNumerators_mem_extLat
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.mem_extLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:08.804062+00:00
-- url     : https://prove2.me/theorems/94992661-dd14-5fbc-b6cc-a5e16ab7cd45
-- title:
--   Interlacing Numerators: mem ext Lat
-- statement:
--   The Interlacing Numerators construction uses the mem ext Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ZetaPhiBranchOperator.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ZetaPhiBranchOperator.lean#L134-L138

import Mathlib
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators

theorem GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.mem_extLat {K : Type} [Field K] [NumberField K] {n : ℕ} (M : Submodule (𝓞 K) (Fin n → K)) (t : K)
    (x : Fin (n + 1) → K) :
    x ∈ extLat M t ↔ (fun a : Fin n => x a.castSucc) ∈ M ∧ ∃ c : 𝓞 K, c • t = x (Fin.last n) := by sorry
