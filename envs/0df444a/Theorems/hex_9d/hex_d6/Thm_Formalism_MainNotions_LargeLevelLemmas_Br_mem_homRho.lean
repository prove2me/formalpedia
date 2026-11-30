-- Prove2me | Theorems.hex_9d.hex_d6.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_mem_homRho
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.mem_homRho
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:50:52.698876+00:00
-- url     : https://prove2.me/theorems/9dd60093-086c-592d-ba2f-5411b5aa8844
-- title:
--   Br: mem hom Rho
-- statement:
--   The Br construction uses the mem hom Rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L564-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L564-L567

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
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)

theorem Formalism.MainNotions.LargeLevelLemmas.Br.mem_homRho {g : ℕ} (Rel : Set (Fin g → S.X' → MatN N i)) (w : Fin g → KOr N i) :
    w ∈ homRho N S Rel ↔ ∀ θ ∈ Rel, ∑ j, Formalism.MainNotions.N.matQ N (S.ψρ (θ j)) (w j) = 0 := by sorry
