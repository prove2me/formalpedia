-- Prove2me | Theorems.hex_da.hex_cc.Thm_Formalism_L2_DIV_ColRec3_face_pt
-- name    : Formalism.L2.DIV.ColRec3.face_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:29:20.3479+00:00
-- url     : https://prove2.me/theorems/dacc99a8-ca2a-5704-9e57-bf289b501a0f
-- title:
--   Col Rec3: face pt
-- statement:
--   The Col Rec3 construction uses the face pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L70-L71

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 X.K G Pl0 I0 Ty T m} {P1 : Subgroup G} {ψ1 : P1 →* X.Kˣ}

theorem Formalism.L2.DIV.ColRec3.face_pt (c : ColRec3 X A3 P1 ψ1) (Zs : DefSub A3.fam3.amb3) (x : c.Mem) (t : A3.fam3.base3.Tup) :
    (c.face Zs).Pt x t = colPer c.hX (c.hP t) c.Xg (c.ker t x) (c.hF t x) (c.hL t) (c.ev Zs t) := by sorry
