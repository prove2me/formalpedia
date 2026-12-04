-- Prove2me | Theorems.hex_56.hex_05.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_latO_le_all
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.latO_le_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:17:02.404917+00:00
-- url     : https://prove2.me/theorems/56053c7a-dd68-5fb9-9ee4-d13db17b07f5
-- title:
--   Level Group Lemmas: lat O le all
-- statement:
--   The Level Group Lemmas construction uses the lat O le all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SbHalfHalfInd.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SbHalfHalfInd.lean#L96-L107

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.latO_le_all {S T : HSp D} (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
    (P : HeightOneSpectrum (𝓞 D.host.F) → Prop) : latO S T ΛS ΛT P ≤ latO S T ΛS ΛT (fun _ => True) := by sorry
