-- Prove2me | Theorems.hex_85.hex_fa.Thm_Formalism_IndefR_Cx_definite_adjoint_closed
-- name    : Formalism.IndefR.Cx.definite_adjoint_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:57:15.67035+00:00
-- url     : https://prove2.me/theorems/85fa16c4-1525-56bc-80bc-d596b94109e9
-- title:
--   Cx: definite adjoint closed
-- statement:
--   The Cx construction uses the definite adjoint closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L61-L73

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

theorem Formalism.IndefR.Cx.definite_adjoint_closed {X : CxData A3.fam3.amb3} {s : ℕ} (hok : A3.fam3.Ok3 s)
    (hH : ∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint) (hK : X.KFormR)
    (hJ : X.JIsoR (cvOf3 A3 P0 ψ0 P1 ψ1)) : X.AdjClosedR := by sorry
