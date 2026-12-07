-- Prove2me | Theorems.hex_8b.hex_8a.Thm_Formalism_IndefR_Fin_latSelfDual
-- name    : Formalism.IndefR.Fin.latSelfDual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:27.840319+00:00
-- url     : https://prove2.me/theorems/8b8a10d3-924a-5b7d-b823-eecec5c15064
-- title:
--   Fin: lat Self Dual
-- statement:
--   The Fin construction uses the lat Self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatSelf.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatSelf.lean#L19-L24

import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatOAnnIffOf
import Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum

theorem Formalism.IndefR.Fin.latSelfDual (D : D7) : LatSelfDual D := by sorry
