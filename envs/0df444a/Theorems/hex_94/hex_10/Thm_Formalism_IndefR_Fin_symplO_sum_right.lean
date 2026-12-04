-- Prove2me | Theorems.hex_94.hex_10.Thm_Formalism_IndefR_Fin_symplO_sum_right
-- name    : Formalism.IndefR.Fin.symplO_sum_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:56:16.970689+00:00
-- url     : https://prove2.me/theorems/9410ef7b-7b34-5e9d-b045-0c9296060520
-- title:
--   Fin: sympl O sum right
-- statement:
--   The Fin construction uses the sympl O sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L38-L40

import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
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
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)

theorem Formalism.IndefR.Fin.symplO_sum_right {ι : Type*} (x : WO S T) (s : Finset ι) (y : ι → WO S T) :
    symplO S T x (∑ i ∈ s, y i) = ∑ i ∈ s, symplO S T x (y i) := by sorry
