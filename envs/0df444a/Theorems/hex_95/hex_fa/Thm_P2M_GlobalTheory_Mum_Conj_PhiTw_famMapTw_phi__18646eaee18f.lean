-- Prove2me | Theorems.hex_95.hex_fa.Thm_P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_phi__18646eaee18f
-- name    : P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_phi__18646eaee18f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:35.091766+00:00
-- url     : https://prove2.me/theorems/95fa13db-0d8c-5342-8846-17857d43a7b1
-- title:
--   P2 M Global Theory Mum Conj Phi Tw fam Map Tw phi  18646eaee18f: P2 M Global Theory Mum Conj Phi Tw fam Map Tw phi  18646eaee18f
-- statement:
--   The P2 M Global Theory Mum Conj Phi Tw fam Map Tw phi  18646eaee18f construction uses the P2 M Global Theory Mum Conj Phi Tw fam Map Tw phi  18646eaee18f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L37-L47

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_phi__18646eaee18f (D : DegPre R) (ρ : Kb R →ₐ[FractionRing R] Kb R) {y y₀ : D.X} (α : D.X)
    {b b₀ : TF (R := R) (Kb R) ⟶ D.P.A} (hy : y₀ = y) (hb : twF ρ ≫ b₀ = b) :
    (fun k => (famMapTw D ρ).left ≫ DegPre.phiφ D (Kb R) y₀ α b₀ k) = DegPre.phiφ D (Kb R) y α b := by sorry

alias «GlobalTheory».«Mum».«Conj».«PhiTw».«famMapTw_phiφ» := P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_phi__18646eaee18f
