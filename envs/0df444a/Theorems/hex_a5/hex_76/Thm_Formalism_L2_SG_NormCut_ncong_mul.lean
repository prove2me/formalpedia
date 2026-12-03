-- Prove2me | Theorems.hex_a5.hex_76.Thm_Formalism_L2_SG_NormCut_ncong_mul
-- name    : Formalism.L2.SG.NormCut.ncong_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:45.873151+00:00
-- url     : https://prove2.me/theorems/a5769755-1d77-5e7d-a948-b4cb4c8045f0
-- title:
--   Norm Cut: ncong mul
-- statement:
--   The Norm Cut construction uses the ncong mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PhaseAtPf.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PhaseAtPf.lean#L22-L34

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

theorem Formalism.L2.SG.NormCut.ncong_mul {x y : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) (hnx : NCong X x) (hny : NCong X y) :
    NCong X (x * y) := by sorry
