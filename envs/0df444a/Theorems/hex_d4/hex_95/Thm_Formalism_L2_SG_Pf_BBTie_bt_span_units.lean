-- Prove2me | Theorems.hex_d4.hex_95.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_units
-- name    : Formalism.L2.SG.Pf.BBTie.bt_span_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:58:25.699447+00:00
-- url     : https://prove2.me/theorems/d495fa22-0698-5da3-86ae-71a52fb4103d
-- title:
--   BBTie: bt span units
-- statement:
--   The BBTie construction uses the bt span units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L280-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L280-L293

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
variable (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.BBTie.bt_span_units {ι : Type*} (u w : ι → (D.s.atP p).Ep) (v : ι → Vp D p)
    (hu : ∀ i, u i ∈ (Z.M p).L.O) (hw : ∀ i, w i ∈ (Z.M p).L.O) (huw : ∀ i, w i * u i = 1) :
    Submodule.span (Z.M p).L.O (Set.range fun i => u i • v i) = Submodule.span (Z.M p).L.O (Set.range v) := by sorry
