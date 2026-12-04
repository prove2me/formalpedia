-- Prove2me | Theorems.hex_d8.hex_1f.Thm_Formalism_IndefR_Cx_lift_coordinates_in_good_part_family
-- name    : Formalism.IndefR.Cx.lift_coordinates_in_good_part_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:58:45.603256+00:00
-- url     : https://prove2.me/theorems/d81f7266-7119-521e-920a-e32919083391
-- title:
--   Cx: lift coordinates in good part family
-- statement:
--   The Cx construction uses the lift coordinates in good part family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L36-L39

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G} {ψ1 : P1 →* Kˣ}
  {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)}
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}

theorem Formalism.IndefR.Cx.lift_coordinates_in_good_part_family (X : CxData A3.fam3.amb3) (b : Bool) :
    X.LiftCoordinatesInGoodPart (crdOf3 A3 P0 ψ0 P1 ψ1 Dc Sp Zsc) (cvOf3 A3 P0 ψ0 P1 ψ1) b := by sorry
