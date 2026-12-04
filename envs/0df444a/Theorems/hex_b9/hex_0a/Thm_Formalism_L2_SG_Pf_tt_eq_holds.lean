-- Prove2me | Theorems.hex_b9.hex_0a.Thm_Formalism_L2_SG_Pf_tt_eq_holds
-- name    : Formalism.L2.SG.Pf.tt_eq_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:01.344957+00:00
-- url     : https://prove2.me/theorems/b90aaa15-e1d5-54b4-bda4-4381b7c64c96
-- title:
--   Pf: tt eq holds
-- statement:
--   The Pf construction uses the tt eq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedFinal.lean#L38-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedFinal.lean#L38-L61

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.tt_eq_holds (TR : TypedRed X) :
    ∏ v, (1 + 3 / (Fintype.card (TR.Fq v) : ℝ)) =
      (1 + 3 / (D.host.g 0 : ℝ)) ^ Module.finrank ℚ X.B.I.F * (1 + 3 / (D.host.g 1 : ℝ)) ^ Module.finrank ℚ X.B.I.F := by sorry
