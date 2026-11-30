-- Prove2me | Theorems.hex_db.hex_4d.Thm_Formalism_MainNotions_DIV_Inh_orbOK_of_class
-- name    : Formalism.MainNotions.DIV.Inh.orbOK_of_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:57.26415+00:00
-- url     : https://prove2.me/theorems/db4df21e-23da-5ee2-a08e-93171b16506a
-- title:
--   Inh: orb OK of class
-- statement:
--   The Inh construction uses the orb OK of class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L74-L75

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.orbOK_of_class (D : D7) (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ D.host.splitBound)
    (hc : (IsResidueClassZero D p ∧ HEv D p) ∨ IsSg D p) : OrbOK D p := by sorry
