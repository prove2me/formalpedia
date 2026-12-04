-- Prove2me | Theorems.hex_9f.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_ChiNMul_e_step__ef6c161db176
-- name    : P2M_Formalism_L2_SG_Pf_ChiNMul_e_step__ef6c161db176
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:45:54.619459+00:00
-- url     : https://prove2.me/theorems/9fb49ed0-abac-57a3-9038-97e335f0aa81
-- title:
--   P2 M Formalism L2 SG Pf Chi NMul e step  ef6c161db176: P2 M Formalism L2 SG Pf Chi NMul e step  ef6c161db176
-- statement:
--   The P2 M Formalism L2 SG Pf Chi NMul e step  ef6c161db176 construction uses the P2 M Formalism L2 SG Pf Chi NMul e step  ef6c161db176 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNMul.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNMul.lean#L28-L35

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_5c.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ChiNMul
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_ChiNMul_e_step__ef6c161db176 {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kset)
    (hc1 : ∀ a : Fin D.R.rS, (X.B.I.fmat x - 1) *ᵥ X.e0 a ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1}))
    (a : Fin D.R.rS) : ∀ v ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1 + 1}),
      (X.B.I.fmat x - 1) *ᵥ v ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1}) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ChiNMul».«e_step'» := P2M_Formalism_L2_SG_Pf_ChiNMul_e_step__ef6c161db176
