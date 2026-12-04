-- Prove2me | Theorems.hex_52.hex_87.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanO_ff
-- name    : Formalism.L2.SG.Pf.BBTie.bt_spanO_ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:05:05.497729+00:00
-- url     : https://prove2.me/theorems/52872b6d-6777-5125-b90b-30a185b22f80
-- title:
--   BBTie: bt span O ff
-- statement:
--   The BBTie construction uses the bt span O ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L707-L725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L707-L725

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

theorem Formalism.L2.SG.Pf.BBTie.bt_spanO_ff (hD : LocDiffC D Z) (p : PlF D) {T T' : ℕ} (F0 : FlagG (VS D) D.R.rS (T : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS (T' : D.host.E))
    (hXL : XLam Λ (lf D F0) = XS D F0) (hXL' : XLam Λ F' = XS D F'.fl) (hz' : F'.zt = F'.fl.z) (Tn T'n : ℕ) :
    Submodule.span (Z.M p).L.O (Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f ∪
      Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f') = lattice₂ D Z.M p (UU Λ (lf D F0) F') := by sorry
