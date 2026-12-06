-- Prove2me | Theorems.hex_5a.hex_64.Thm_GlobalTheory_LocExt_perp_le
-- name    : GlobalTheory.LocExt.perp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:03:47.977526+00:00
-- url     : https://prove2.me/theorems/5a64bd35-16d3-5e43-8353-843612f175b2
-- title:
--   Loc Ext: perp le
-- statement:
--   The Loc Ext construction uses the perp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L179-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L179-L224

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocExt
variable {D : D7}

theorem GlobalTheory.LocExt.perp_le (Z : LocDat D) (p : PlF D) {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {v : Vp D p}
    (hv : v ∈ (locH Z p).perp ((locH Z p).X (scaled Z p (frame F)))) :
    v ∈ Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (orth (VS D) (Xsp F) : Set (VS D).V)) := by sorry
