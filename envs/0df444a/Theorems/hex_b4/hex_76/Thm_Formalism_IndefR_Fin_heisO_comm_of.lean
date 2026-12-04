-- Prove2me | Theorems.hex_b4.hex_76.Thm_Formalism_IndefR_Fin_heisO_comm_of
-- name    : Formalism.IndefR.Fin.heisO_comm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:12:47.687922+00:00
-- url     : https://prove2.me/theorems/b4766343-9c80-55ce-aadc-abc70f67fd87
-- title:
--   Fin: heis O comm of
-- statement:
--   The Fin construction uses the heis O comm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceAt.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceAt.lean#L43-L46

import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Definitions.hex_c0.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourUniq
import Definitions.hex_58.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_HeisSt
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)

theorem Formalism.IndefR.Fin.heisO_comm_of {u a : WO S T} (h : symplO S T u a = 0) (f : WO S T → ℂ) :
    heisO ψ S T u (heisO ψ S T a f) = heisO ψ S T a (heisO ψ S T u f) := by sorry
