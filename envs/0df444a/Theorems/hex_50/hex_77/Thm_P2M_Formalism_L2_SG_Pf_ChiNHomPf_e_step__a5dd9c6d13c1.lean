-- Prove2me | Theorems.hex_50.hex_77.Thm_P2M_Formalism_L2_SG_Pf_ChiNHomPf_e_step__a5dd9c6d13c1
-- name    : P2M_Formalism_L2_SG_Pf_ChiNHomPf_e_step__a5dd9c6d13c1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:17.99161+00:00
-- url     : https://prove2.me/theorems/50775cbc-afa6-5a29-be58-c0e19e5ecccc
-- title:
--   P2 M Formalism L2 SG Pf Chi NHom Pf e step  a5dd9c6d13c1: P2 M Formalism L2 SG Pf Chi NHom Pf e step  a5dd9c6d13c1
-- statement:
--   The P2 M Formalism L2 SG Pf Chi NHom Pf e step  a5dd9c6d13c1 construction uses the P2 M Formalism L2 SG Pf Chi NHom Pf e step  a5dd9c6d13c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNHomPf.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNHomPf.lean#L29-L36

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_76.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNHomPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ChiNHomPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_ChiNHomPf_e_step__a5dd9c6d13c1 {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kset)
    (hc1 : ∀ a : Fin D.R.rS, (X.B.I.fmat x - 1) *ᵥ X.e0 a ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1}))
    (a : Fin D.R.rS) : ∀ v ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1 + 1}),
      (X.B.I.fmat x - 1) *ᵥ v ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1}) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ChiNHomPf».«e_step'» := P2M_Formalism_L2_SG_Pf_ChiNHomPf_e_step__a5dd9c6d13c1
