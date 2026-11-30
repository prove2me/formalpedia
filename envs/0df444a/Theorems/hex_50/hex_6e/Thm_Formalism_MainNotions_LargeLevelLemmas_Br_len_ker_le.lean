-- Prove2me | Theorems.hex_50.hex_6e.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_len_ker_le
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.len_ker_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:38.707088+00:00
-- url     : https://prove2.me/theorems/506e3a57-902f-4ac9-b2f2-8790ed252e55
-- title:
--   Br: len ker le
-- statement:
--   The Br construction uses the len ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L149-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L149-L200

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type*} [Ring A]
  [Algebra O A] {δ : Type*} [Fintype δ] {Q : Type*} [AddCommGroup Q] [Module O Q]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.len_ker_le (F : A →ₗ[O] Matrix δ δ O) (κ : (δ → KO O) →ₗ[O] Q)
    (hκ : Function.Injective κ) (actQ : Matrix δ δ O → Q →ₗ[O] Q)
    (hact : ∀ B v, actQ B (κ v) = κ (relMap O (KO O) B v)) {g m : ℕ}
    (P : Matrix (Fin m) (Fin g) A) (H : Submodule O (Fin g → Q))
    (hH : ∀ w : Fin g → Q, (∀ θ ∈ Submodule.span O (Set.range (fun k => P k)),
      ∑ j, actQ (F (θ j)) (w j) = 0) → w ∈ H) :
    Module.length O (LinearMap.ker (relMap O (KO O) (bigRect F P))) ≤ Module.length O H := by sorry
