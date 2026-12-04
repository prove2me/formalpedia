-- Prove2me | Theorems.hex_96.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_BBTie_bt_X_orth__81c358c0fb33
-- name    : P2M_Formalism_L2_SG_Pf_BBTie_bt_X_orth__81c358c0fb33
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:10.589054+00:00
-- url     : https://prove2.me/theorems/96fc9bb0-0f8f-5524-bdb0-5f827de8280b
-- title:
--   P2 M Formalism L2 SG Pf BBTie bt X orth  81c358c0fb33: P2 M Formalism L2 SG Pf BBTie bt X orth  81c358c0fb33
-- statement:
--   The P2 M Formalism L2 SG Pf BBTie bt X orth  81c358c0fb33 construction uses the P2 M Formalism L2 SG Pf BBTie bt X orth  81c358c0fb33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1047-L1051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1047-L1051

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_BBTie_bt_X_orth__81c358c0fb33 {T : E} (F : FlagG S r T) {x y : S.V} (hx : x ∈ F.X) (hy : y ∈ F.Xplus) :
    S.hT y x = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«BBTie».«bt_X_orth'» := P2M_Formalism_L2_SG_Pf_BBTie_bt_X_orth__81c358c0fb33
