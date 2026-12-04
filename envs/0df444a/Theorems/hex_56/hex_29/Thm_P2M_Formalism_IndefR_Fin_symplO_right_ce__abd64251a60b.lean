-- Prove2me | Theorems.hex_56.hex_29.Thm_P2M_Formalism_IndefR_Fin_symplO_right_ce__abd64251a60b
-- name    : P2M_Formalism_IndefR_Fin_symplO_right_ce__abd64251a60b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:50:35.333487+00:00
-- url     : https://prove2.me/theorems/56290c70-7c9e-59c5-860c-394e3ddf1d46
-- title:
--   P2 M Formalism Indef R Fin sympl O right ce  abd64251a60b: P2 M Formalism Indef R Fin sympl O right ce  abd64251a60b
-- statement:
--   The P2 M Formalism Indef R Fin sympl O right ce  abd64251a60b construction uses the P2 M Formalism Indef R Fin sympl O right ce  abd64251a60b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AffineProjectionSplitting.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AffineProjectionSplitting.lean#L39-L49

import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AffineProjectionSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)

theorem P2M_Formalism_IndefR_Fin_symplO_right_ce__abd64251a60b {e₁ : AE D} {x y : WO S T} (hx : IsHalf e₁ x) :
    symplO S T x y = symplO S T x (y.map (fun a => cA D e₁ * a)) := by sorry

alias «Formalism».«IndefR».«Fin».«symplO_right_ce₁» := P2M_Formalism_IndefR_Fin_symplO_right_ce__abd64251a60b
