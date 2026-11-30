-- Prove2me | Theorems.hex_a7.hex_1d.Thm_Formalism_MainNotions_N_Ln03_map_eval_psPi
-- name    : Formalism.MainNotions.N.Ln03.map_eval_psPi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:31:40.561854+00:00
-- url     : https://prove2.me/theorems/a71d1f33-dee7-526a-badb-c66619f6a72c
-- title:
--   Ln03: map eval ps Pi
-- statement:
--   The Ln03 construction uses the map eval ps Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEvalPsPi.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEvalPsPi.lean#L31-L34

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct

theorem Formalism.MainNotions.N.Ln03.map_eval_psPi {ι R : Type} [CommRing R] (f : ι → PowerSeries R) (i : ι) :
    PowerSeries.map (Pi.evalRingHom (fun _ => R) i) (psPi ι R f) = f i := by sorry
