-- Prove2me | Theorems.hex_d1.hex_ce.Thm_Formalism_IndefR_Fin_heisO_heisO
-- name    : Formalism.IndefR.Fin.heisO_heisO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:33:53.029655+00:00
-- url     : https://prove2.me/theorems/d1ce0d24-c24b-5692-b811-8eefaf24886f
-- title:
--   Fin: heis O heis O
-- statement:
--   The Fin construction uses the heis O heis O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceHeis.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceHeis.lean#L36-L42

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_da.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulFinsum
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_fc.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceHeis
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

theorem Formalism.IndefR.Fin.heisO_heisO (w w' : WO S T) (f : WO S T → ℂ) :
    heisO ψ S T w (heisO ψ S T w' f) = ψ (symplOH S T w w') • heisO ψ S T (w + w') f := by sorry
