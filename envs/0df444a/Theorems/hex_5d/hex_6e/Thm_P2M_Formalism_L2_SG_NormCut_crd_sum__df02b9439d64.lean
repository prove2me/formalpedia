-- Prove2me | Theorems.hex_5d.hex_6e.Thm_P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64
-- name    : P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:27:03.141393+00:00
-- url     : https://prove2.me/theorems/5d6e24ea-1552-5d59-ae8f-e57d45b71dc2
-- title:
--   P2 M Formalism L2 SG Norm Cut crd sum  df02b9439d64: P2 M Formalism L2 SG Norm Cut crd sum  df02b9439d64
-- statement:
--   The P2 M Formalism L2 SG Norm Cut crd sum  df02b9439d64 construction uses the P2 M Formalism L2 SG Norm Cut crd sum  df02b9439d64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L76-L78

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

theorem P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64 {ι : Type} (t : Finset ι) (f : ι → (VS D).V) : X.crd (∑ i ∈ t, f i) = ∑ i ∈ t, X.crd (f i) := by sorry

alias «Formalism».«L2».«SG».«NormCut».«crd_sum'» := P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64
