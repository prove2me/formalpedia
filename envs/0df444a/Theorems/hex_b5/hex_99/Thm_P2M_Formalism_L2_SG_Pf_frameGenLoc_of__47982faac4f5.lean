-- Prove2me | Theorems.hex_b5.hex_99.Thm_P2M_Formalism_L2_SG_Pf_frameGenLoc_of__47982faac4f5
-- name    : P2M_Formalism_L2_SG_Pf_frameGenLoc_of__47982faac4f5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:25.758267+00:00
-- url     : https://prove2.me/theorems/b5996d7a-3624-51ca-8e1f-8e9b4ae88929
-- title:
--   P2 M Formalism L2 SG Pf frame Gen Loc of  47982faac4f5: P2 M Formalism L2 SG Pf frame Gen Loc of  47982faac4f5
-- statement:
--   The P2 M Formalism L2 SG Pf frame Gen Loc of  47982faac4f5 construction uses the P2 M Formalism L2 SG Pf frame Gen Loc of  47982faac4f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1756-L1767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1756-L1767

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
open BBTie

theorem P2M_Formalism_L2_SG_Pf_frameGenLoc_of__47982faac4f5 (hDN : Formalism.L2.SG.GramJoint.DNeZeroAt) (Z : LocDat D) (hE : LocEqC D Z)
    (hS : LocSatC D Z) (hD : LocDiffC D Z) (hDu : LocUnimodC D Z)
    {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hR : IsRowLat D F0 Λ) (hPD : PD D Λ (lf D F0) u' F') (hMI : MplusIndep Λ (lf D F0) (gS D) F')
    (hG : Gval (lf D F0) F' ≠ 0) :
    IsGeneric Λ (gS D) (lf D F0) F' ↔
      ∀ p : PlF D, (locH Z p).IsGeneric (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) := by sorry

alias «Formalism».«L2».«SG».«Pf».«frameGenLoc_of'» := P2M_Formalism_L2_SG_Pf_frameGenLoc_of__47982faac4f5
