-- Prove2me | Theorems.hex_4c.hex_6f.Thm_Formalism_L2_SG_NormCut_Z_pair_Mo
-- name    : Formalism.L2.SG.NormCut.Z_pair_Mo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:22:25.304921+00:00
-- url     : https://prove2.me/theorems/4c6f4d9d-8447-5b41-bcc6-4df2f1fd54aa
-- title:
--   Norm Cut: Z pair Mo
-- statement:
--   The Norm Cut construction uses the Z pair Mo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PhaseAtPf.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PhaseAtPf.lean#L36-L44

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_07.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PhaseAtPf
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
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.NormCut.Z_pair_Mo {w : VA X.B.I} (hw : w ∈ X.B.I.Lf) {S : Set (VA X.B.I)}
    (hS : ∀ s ∈ S, ZMod' X.B.I X.B.g (hA X.B.I w s)) :
    ∀ v ∈ Mo X.B.I X.B.g S, ZMod' X.B.I X.B.g (hA X.B.I w v) := by sorry
