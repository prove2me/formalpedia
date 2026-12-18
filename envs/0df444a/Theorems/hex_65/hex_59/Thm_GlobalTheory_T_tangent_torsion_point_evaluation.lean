-- Prove2me | Theorems.hex_65.hex_59.Thm_GlobalTheory_T_tangent_torsion_point_evaluation
-- name    : GlobalTheory.T.tangent_torsion_point_evaluation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:43:18.086098+00:00
-- url     : https://prove2.me/theorems/65597198-713e-5e37-a692-bb4064e35f0e
-- title:
--   T: tangent torsion point evaluation
-- statement:
--   The T construction uses the tangent torsion point evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentTorsionPointEvaluationStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentTorsionPointEvaluationStatement.lean#L20-L21

import Mathlib
import Definitions.hex_17.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTorsionPointEvaluation
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTorsionPointEvaluationStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tangent_torsion_point_evaluation : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n), SpecProp θ n hs → ∀ (x : Pdiv.LieG G) (h : zeroSec R R ≫ x.1 = η[G]) (w : Wmod G) (a : GG.A n), dUnit R a = cnθ θ n hs w → (θ.pt n _ (tanTors p n x) a).snd = Ideal.Quotient.mk _ (Phi x.1 h w) := by sorry
