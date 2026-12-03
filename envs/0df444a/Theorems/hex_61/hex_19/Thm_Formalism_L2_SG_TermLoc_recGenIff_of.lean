-- Prove2me | Theorems.hex_61.hex_19.Thm_Formalism_L2_SG_TermLoc_recGenIff_of
-- name    : Formalism.L2.SG.TermLoc.recGenIff_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:21:52.812366+00:00
-- url     : https://prove2.me/theorems/61192387-4cdd-5e31-bcd5-89fc26604d6f
-- title:
--   Term Loc: rec Gen Iff of
-- statement:
--   The Term Loc construction uses the rec Gen Iff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermLoc.lean#L386-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermLoc.lean#L386-L398

import Mathlib
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem Formalism.L2.SG.TermLoc.recGenIff_of (Z : LocDat D) (Y : TermTie D) (u u' : D.what₂.Word) (hY : RecBBGlob D Y u u')
    (hR : RecBBTie D Z Y u u')
    (hMI : ∀ γ : D.s.Term u u', MplusIndep (Y.abelian₂ γ) (Y.fl γ) (gS D) (Y.fl' γ)) (γ : D.s.Term u u') :
    D.s.generic γ ↔ ∀ p : PlF D, ¬ LocNG.BBne (H := locH Z p) (locY D Z Y γ p) := by sorry
