-- Prove2me | Theorems.hex_9b.hex_ef.Thm_Formalism_IndefR_CxPass_ratLev_at
-- name    : Formalism.IndefR.CxPass.ratLev_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:48.96654+00:00
-- url     : https://prove2.me/theorems/9befa6a3-a094-524a-8413-eeb10747f052
-- title:
--   Cx Pass: rat Lev at
-- statement:
--   The Cx Pass construction uses the rat Lev at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L594-L609
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L594-L609

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators

theorem Formalism.IndefR.CxPass.ratLev_at {t : A.fam.base.Tup} {ρ : G → X.FC t →ₗ[ℂ] X.FC t} {gE : Representation ℂ G X.EE}
    (H : Hyp A.fam.base.v0.embedding (X.jR t) (A.fam.R t).r ρ gE (X.Θ t)) (hRZ : X.RatZ) {cv : CrdV A.fam.amb}
    {b : Bool} (ℓ : Lvl K G) (hℓ : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hv : cv.v0R X.zs b t = BlockGood.goodR (A.fam.R t) ℓ) :
    Submodule.span ℂ (Set.range fun x : Fin ((A.fam.R t).dZ ℓ (X.Z t)) → K => X.jR t ((A.fam.R t).toF ℓ (X.Z t) x)) =
      LinearMap.range (LinearMap.adjoint (X.Θ t)) ⊓ X.V0C cv b t := by sorry
