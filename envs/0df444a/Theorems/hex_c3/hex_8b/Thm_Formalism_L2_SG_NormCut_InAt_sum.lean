-- Prove2me | Theorems.hex_c3.hex_8b.Thm_Formalism_L2_SG_NormCut_InAt_sum
-- name    : Formalism.L2.SG.NormCut.InAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:27:03.233387+00:00
-- url     : https://prove2.me/theorems/c38be132-4d7f-5aef-a0be-e95674918dfb
-- title:
--   Norm Cut: In At sum
-- statement:
--   The Norm Cut construction uses the In At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L55-L57

import Mathlib
import Definitions.hex_50.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianModuleBetaCongruence
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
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

theorem Formalism.L2.SG.NormCut.InAt_sum {ι : Type} (t : Finset ι) (f : ι → VA X.B.I) (h : ∀ i ∈ t, InAt X.B.I X.B.g X.B.g (f i)) :
    InAt X.B.I X.B.g X.B.g (∑ i ∈ t, f i) := by sorry
