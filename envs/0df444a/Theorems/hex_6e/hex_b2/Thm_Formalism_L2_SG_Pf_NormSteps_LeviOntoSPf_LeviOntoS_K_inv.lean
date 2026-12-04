-- Prove2me | Theorems.hex_6e.hex_b2.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviOntoS_K_inv
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviOntoS_K_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:25:56.115158+00:00
-- url     : https://prove2.me/theorems/6eb2afaa-9448-5fb9-98ce-80457b5ae47f
-- title:
--   Levi Onto SPf: Levi Onto S K inv
-- statement:
--   The Levi Onto SPf construction uses the Levi Onto S K inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviOntoS.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviOntoS.lean#L115-L116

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

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviOntoS_K_inv {κ : X.B.I.Gf} (hκ : κ ∈ X.B.I.Kset) : κ⁻¹ ∈ X.B.I.Kset := by sorry
