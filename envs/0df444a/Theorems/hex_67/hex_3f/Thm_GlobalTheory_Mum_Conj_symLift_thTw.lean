-- Prove2me | Theorems.hex_67.hex_3f.Thm_GlobalTheory_Mum_Conj_symLift_thTw
-- name    : GlobalTheory.Mum.Conj.symLift_thTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:42:27.776524+00:00
-- url     : https://prove2.me/theorems/673ff42a-df68-5e4d-9b91-b3cebee04bd4
-- title:
--   Conj: sym Lift th Tw
-- statement:
--   The Conj construction uses the sym Lift th Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLiftGaloisTwistOfConjugatePoint.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLiftGaloisTwistOfConjugatePoint.lean#L11-L22

import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLiftGaloisTwistOfConjugatePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj

theorem GlobalTheory.Mum.Conj.symLift_thTw : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (N : ℕ) (τ : Kb R →ₐ[FractionRing R] Kb R) (x x' : TFK (R := R) (Kb R) ⟶ A.A) (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) (Kb R))), SymLift A.A A.L N N x θ → x'.left = spMap τ.toRingHom ≫ x.left → SymLift A.A A.L N N x' (thTw A N τ θ) := by sorry
