-- Prove2me | Theorems.hex_5d.hex_ed.Thm_Formalism_MainNotions_BlochKatoDuality_Br_locConst_mk
-- name    : Formalism.MainNotions.BlochKatoDuality.Br.locConst_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:15:48.170326+00:00
-- url     : https://prove2.me/theorems/5ded0ce1-0e42-4aeb-882d-8bc5badb1bd0
-- title:
--   Br: loc Const mk
-- statement:
--   The Br construction uses the loc Const mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L393-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L393-L411

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br

theorem Formalism.MainNotions.BlochKatoDuality.Br.locConst_mk {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (T : Submodule O V) (hT : IsOpen (T : Set V)) {Z : Type}
    [TopologicalSpace Z] (f : Z → V) (hf : Continuous f) :
    IsLocallyConstant (fun z => (Submodule.Quotient.mk (f z) : V ⧸ T)) := by sorry
