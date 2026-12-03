-- Prove2me | Theorems.hex_b7.hex_28.Thm_Formalism_L2_SG_Pf_AtPt_isUp_map
-- name    : Formalism.L2.SG.Pf.AtPt.isUp_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:47:24.154149+00:00
-- url     : https://prove2.me/theorems/b72859ec-63fb-56f8-88fe-33c685c1e285
-- title:
--   At Pt: is Up map
-- statement:
--   The At Pt construction uses the is Up map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L151-L153

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.isUp_map {S : Type*} [CommRing S] (f : R →+* S) {U : Matrix (Fin n) (Fin n) R} (h : IsUp U) :
    IsUp (U.map f) := by sorry
