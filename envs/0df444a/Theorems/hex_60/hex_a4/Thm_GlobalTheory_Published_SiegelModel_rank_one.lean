-- Prove2me | Theorems.hex_60.hex_a4.Thm_GlobalTheory_Published_SiegelModel_rank_one
-- name    : GlobalTheory.Published.SiegelModel.rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:38.492141+00:00
-- url     : https://prove2.me/theorems/60a48999-cd04-535e-923c-d8f8f5b0dc4e
-- title:
--   Siegel Model: rank one
-- statement:
--   The Siegel Model construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConjInvIff.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConjInvIff.lean#L63-L72

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem GlobalTheory.Published.SiegelModel.rank_one (h : HermFam K (Fin 1 → K)) (L : Submodule (𝓞 K) (Fin 1 → K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (h' : HermFam K' (Fin 1 → K')) (x : Fin 1 → K'),
      IsBC h h' ∧ x ≠ 0 ∧ deg h L / (1 : ℕ) - Real.log (1 : ℕ) / 2 - ε ≤ deg h' (lineLat (latBC K' L) x) := by sorry
