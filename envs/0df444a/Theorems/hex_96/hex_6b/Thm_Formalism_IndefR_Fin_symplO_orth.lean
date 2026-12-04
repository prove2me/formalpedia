-- Prove2me | Theorems.hex_96.hex_6b.Thm_Formalism_IndefR_Fin_symplO_orth
-- name    : Formalism.IndefR.Fin.symplO_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:58.482476+00:00
-- url     : https://prove2.me/theorems/966b68d5-8c31-50de-94fb-b133761e9399
-- title:
--   Fin: sympl O orth
-- statement:
--   The Fin construction uses the sympl O orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceSum.lean#L30-L36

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

theorem Formalism.IndefR.Fin.symplO_orth {a b : AE D} (hab : a * cA D b = 0) {x y : WO S T} (hx : IsHalf a x) (hy : IsHalf b y) :
    symplO S T x y = 0 := by sorry
