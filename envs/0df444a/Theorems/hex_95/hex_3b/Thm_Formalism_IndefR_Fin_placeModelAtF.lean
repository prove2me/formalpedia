-- Prove2me | Theorems.hex_95.hex_3b.Thm_Formalism_IndefR_Fin_placeModelAtF
-- name    : Formalism.IndefR.Fin.placeModelAtF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:02.59375+00:00
-- url     : https://prove2.me/theorems/953b75de-ac12-5b5b-b873-1a6a249f791b
-- title:
--   Fin: place Model At F
-- statement:
--   The Fin construction uses the place Model At F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceFinal.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceFinal.lean#L13-L13

import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Fin.placeModelAtF (D : Formalism.BasicNotions.D7) : PlaceModelAt D := by sorry
