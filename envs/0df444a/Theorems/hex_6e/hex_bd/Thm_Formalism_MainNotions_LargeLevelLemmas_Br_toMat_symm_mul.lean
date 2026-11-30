-- Prove2me | Theorems.hex_6e.hex_bd.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_toMat_symm_mul
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.toMat_symm_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:09:00.868182+00:00
-- url     : https://prove2.me/theorems/6ebd80e5-54df-40b9-86a8-ecdbb311d3fd
-- title:
--   Br: to Mat symm mul
-- statement:
--   The Br construction uses the to Mat symm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L64-L68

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

theorem Formalism.MainNotions.LargeLevelLemmas.Br.toMat_symm_mul (c : (n → K) ≃ₗ[K] (d → K)) :
    LinearMap.toMatrix' c.symm.toLinearMap * LinearMap.toMatrix' c.toLinearMap = 1 := by sorry
