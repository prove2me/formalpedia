-- Prove2me | Theorems.hex_78.hex_29.Thm_Formalism_IndefR_CxPass_definite_hypotheses_of_unitary
-- name    : Formalism.IndefR.CxPass.definite_hypotheses_of_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:49:45.839389+00:00
-- url     : https://prove2.me/theorems/782932be-a7b3-53ce-a7df-554a879d1d25
-- title:
--   Cx Pass: definite hypotheses of unitary
-- statement:
--   The Cx Pass construction uses the definite hypotheses of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L81-L91

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
open LevelOperators

theorem Formalism.IndefR.CxPass.definite_hypotheses_of_unitary {s : ℕ} (hok : A3.fam3.Ok3 s) (hK : X.KFormR) (cv : CrdV A3.fam3.amb3)
    (hcv : ∀ t (x y : A3.fam3.amb3.FR t), cv.hR t x y = CSDForm.csumForm (A3.fam3.F.R t).S x y)
    (hJ : X.JIsoR cv) {gE : Representation ℂ G X.EE} (hU : GUnit3 X gE) (hG : GEquiv3 A3 X gE)
    (t : A3.fam3.base3.Tup) :
    Hyp A3.fam3.base3.v0.embedding (X.jR t) (A3.fam3.F.R t).r (fun g => X.opC t (Sum.inr g)) gE (X.Θ t) := by sorry
