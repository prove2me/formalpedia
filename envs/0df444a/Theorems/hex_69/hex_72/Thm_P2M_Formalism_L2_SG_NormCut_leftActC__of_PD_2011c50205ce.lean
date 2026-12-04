-- Prove2me | Theorems.hex_69.hex_72.Thm_P2M_Formalism_L2_SG_NormCut_leftActC__of_PD_2011c50205ce
-- name    : P2M_Formalism_L2_SG_NormCut_leftActC__of_PD_2011c50205ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:17.745079+00:00
-- url     : https://prove2.me/theorems/6972cea5-e77c-5a77-a01b-ab1a5f144a05
-- title:
--   P2 M Formalism L2 SG Norm Cut left Act C  of PD 2011c50205ce: P2 M Formalism L2 SG Norm Cut left Act C  of PD 2011c50205ce
-- statement:
--   The P2 M Formalism L2 SG Norm Cut left Act C  of PD 2011c50205ce construction uses the P2 M Formalism L2 SG Norm Cut left Act C  of PD 2011c50205ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormExpSatHolds.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormExpSatHolds.lean#L23-L35

import Mathlib
import Definitions.hex_ff.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramCPf
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_d5.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMassC
import Definitions.hex_01.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLFinal
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_f9.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormExpSatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut

theorem P2M_Formalism_L2_SG_NormCut_leftActC__of_PD_2011c50205ce (hPD : ∀ D : D7, Formalism.L2.SG.Saturated.PDIso D) : Formalism.L2.SG.Pf.SatGramActL.LeftActC' := by sorry

alias «Formalism».«L2».«SG».«NormCut».«leftActC'_of_PD» := P2M_Formalism_L2_SG_NormCut_leftActC__of_PD_2011c50205ce
