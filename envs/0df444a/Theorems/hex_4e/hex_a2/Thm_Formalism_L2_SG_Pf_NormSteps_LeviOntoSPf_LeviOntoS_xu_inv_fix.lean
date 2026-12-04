-- Prove2me | Theorems.hex_4e.hex_a2.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviOntoS_xu_inv_fix
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviOntoS_xu_inv_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:26:02.952392+00:00
-- url     : https://prove2.me/theorems/4ea22a1d-c8f4-5d66-b176-9c171761e235
-- title:
--   Levi Onto SPf: Levi Onto S xu inv fix
-- statement:
--   The Levi Onto SPf construction uses the Levi Onto S xu inv fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviOntoS.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviOntoS.lean#L84-L91

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X) (u : D.what₂.Word)
variable (X)
variable {X}

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviOntoS_xu_inv_fix (y : Fin X.B.I.n → X.B.I.E)
    (hy : X.B.I.fmat (X.xu u) *ᵥ incl X.B.I y = incl X.B.I y) :
    X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I y = incl X.B.I y := by sorry
