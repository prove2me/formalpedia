-- Prove2me | Theorems.hex_50.hex_0c.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kap_mk
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.kap_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:50:38.460338+00:00
-- url     : https://prove2.me/theorems/500cde1a-8bdb-5a20-8b97-cf6d4c843b54
-- title:
--   Br: kap mk
-- statement:
--   The Br construction uses the kap mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L378-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L378-L384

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
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (δ : Type*) [Fintype δ]
  [DecidableEq δ]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.kap_mk (v : δ → FractionRing O) :
    kap O δ (fun b => Submodule.Quotient.mk (v b)) = Submodule.Quotient.mk v := by sorry
