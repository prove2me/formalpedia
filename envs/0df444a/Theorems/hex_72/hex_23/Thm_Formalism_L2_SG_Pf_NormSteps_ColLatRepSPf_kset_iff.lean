-- Prove2me | Theorems.hex_72.hex_23.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_kset_iff
-- name    : Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf.kset_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:09.540737+00:00
-- url     : https://prove2.me/theorems/7223d806-ee73-5658-929f-ce14a7e5cc31
-- title:
--   Col Lat Rep SPf: kset iff
-- statement:
--   The Col Lat Rep SPf construction uses the kset iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsColLatRepS.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsColLatRepS.lean#L186-L188

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf.kset_iff {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kset) (w : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :
    X.B.I.fmat k *ᵥ w ∈ X.B.I.Lf ↔ w ∈ X.B.I.Lf := by sorry
