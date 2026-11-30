-- Prove2me | Theorems.hex_8a.hex_a0.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_bigMat_conj
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.bigMat_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:56:07.344577+00:00
-- url     : https://prove2.me/theorems/8aa072aa-df83-5c78-a281-a873c0a82c34
-- title:
--   Br: big Mat conj
-- statement:
--   The Br construction uses the big Mat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L40-L48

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
variable {R K : Type*} [CommRing K] {g n d : Type*} [Fintype g] [DecidableEq g] [Fintype n]
  [DecidableEq n] [Fintype d] [DecidableEq d]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.bigMat_conj (F : R → Matrix n n K) (Cm : Matrix d n K) (Cm' : Matrix n d K)
    (Θ : Matrix g g R) :
    bigMat (fun a => Cm * F a * Cm') Θ =
      (kroneckerMap (· * ·) (1 : Matrix g g K) Cm) * bigMat F Θ *
        (kroneckerMap (· * ·) (1 : Matrix g g K) Cm') := by sorry
