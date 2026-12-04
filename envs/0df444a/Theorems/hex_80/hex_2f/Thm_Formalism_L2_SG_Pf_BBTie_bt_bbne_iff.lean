-- Prove2me | Theorems.hex_80.hex_2f.Thm_Formalism_L2_SG_Pf_BBTie_bt_bbne_iff
-- name    : Formalism.L2.SG.Pf.BBTie.bt_bbne_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:13:21.901407+00:00
-- url     : https://prove2.me/theorems/802f4a51-482c-58e3-a5ab-9f493295ea6b
-- title:
--   BBTie: bt bbne iff
-- statement:
--   The BBTie construction uses the bt bbne iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L122-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L122-L153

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

theorem Formalism.L2.SG.Pf.BBTie.bt_bbne_iff (hS : LocSatC D Z) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS)
    (Λ N : Submodule (𝓞 D.host.E) (VS D).V) (W : Submodule D.host.E (VS D).V) (hΛ : Λ.FG)
    (hL : t.abelian₂ = lattice₂ D Z.M p Λ)
    (hO : Submodule.span (Z.M p).L.O (Set.range ((locH Z p).MMfam t)) = lattice₂ D Z.M p N)
    (hE : Submodule.span (D.s.atP p).Ep (Set.range ((locH Z p).MMfam t)) =
      Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (W : Set (VS D).V)))
    (hNΛ : lattice₂ D Z.M p N ≤ lattice₂ D Z.M p Λ) :
    LocNG.BBne (H := locH Z p) t ↔ lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) ≠ lattice₂ D Z.M p N := by sorry
