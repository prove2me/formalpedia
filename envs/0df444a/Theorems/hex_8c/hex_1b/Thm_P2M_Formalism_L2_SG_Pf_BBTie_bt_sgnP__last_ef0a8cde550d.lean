-- Prove2me | Theorems.hex_8c.hex_1b.Thm_P2M_Formalism_L2_SG_Pf_BBTie_bt_sgnP__last_ef0a8cde550d
-- name    : P2M_Formalism_L2_SG_Pf_BBTie_bt_sgnP__last_ef0a8cde550d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:17.042762+00:00
-- url     : https://prove2.me/theorems/8c1b9695-09b1-5da2-b815-c75593bf6e2c
-- title:
--   P2 M Formalism L2 SG Pf BBTie bt sgn P  last ef0a8cde550d: P2 M Formalism L2 SG Pf BBTie bt sgn P  last ef0a8cde550d
-- statement:
--   The P2 M Formalism L2 SG Pf BBTie bt sgn P  last ef0a8cde550d construction uses the P2 M Formalism L2 SG Pf BBTie bt sgn P  last ef0a8cde550d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1133-L1137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1133-L1137

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)

theorem P2M_Formalism_L2_SG_Pf_BBTie_bt_sgnP__last_ef0a8cde550d (p : PlF D) : sgnP' D p (Fin.last D.R.rS) = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«BBTie».«bt_sgnP'_last» := P2M_Formalism_L2_SG_Pf_BBTie_bt_sgnP__last_ef0a8cde550d
