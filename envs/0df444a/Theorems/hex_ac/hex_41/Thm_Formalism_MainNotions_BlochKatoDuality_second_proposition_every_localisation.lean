-- Prove2me | Theorems.hex_ac.hex_41.Thm_Formalism_MainNotions_BlochKatoDuality_second_proposition_every_localisation
-- name    : Formalism.MainNotions.BlochKatoDuality.second_proposition_every_localisation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:52:23.452633+00:00
-- url     : https://prove2.me/theorems/ac41e3d5-00b5-5bca-9ae5-535fb1579750
-- title:
--   Bloch Kato Duality: second proposition every localisation
-- statement:
--   The Bloch Kato Duality construction uses the second proposition every localisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L1405-L1407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L1405-L1407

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

theorem Formalism.MainNotions.BlochKatoDuality.second_proposition_every_localisation (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (h2 : adm2 D) (h3 : adm3 D) (h5 : adm5 D)
    (h6 : adm6 D) : Conclusion2 D := by sorry
