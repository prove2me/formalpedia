-- Prove2me | Theorems.hex_b1.hex_31.Thm_GlobalTheory_T_exponential_map_origin_identity
-- name    : GlobalTheory.T.exponential_map_origin_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:10.161918+00:00
-- url     : https://prove2.me/theorems/b1318a9e-f9c8-5a04-93e7-0a5297b45986
-- title:
--   T: exponential map origin identity
-- statement:
--   The T construction uses the exponential map origin identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExponentialMapOriginIdentityStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExponentialMapOriginIdentityStatement.lean#L13-L14

import Mathlib
import Definitions.hex_9c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialMapOriginIdentity
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_63.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialMapOriginIdentityStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exponential_map_origin_identity : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (x : OddPrimesWithRootsOfUnity Z) (σ : c.F →+* ℂ) (g : ℕ) (y : CxPts (genStr Z) σ) (ε : (Fin g → ℂ) → (Sp ℂ ⟶ Z.t.G.left)), ε 0 = (1 : Over.mk (y.1 ≫ genι Z) ⟶ Z.t.G).left → (∀ v, IsTanAtG Z.t (y.1 ≫ genι Z) v → ∃! w, IsDerivAt0 ε w v) → ∀ (f F : EigFrame Z σ (y.1 ≫ genι Z)) (W Wf : Letter Dw → Fin g → ℂ), (∀ z : Letter Dw, IsDerivAt0 ε (W z) (f.v z.1 z.2)) → (∀ z : Letter Dw, IsDerivAt0 ε (Wf z) (F.v z.1 z.2)) → ∀ (τ : E →+* ℂ) (v : Fin (Dw.mult τ) → ℂ), ∃ u : Fin (Dw.mult τ) → ℂ, ∑ b, v b • W ⟨τ, b⟩ = ∑ a, u a • Wf ⟨τ, a⟩ ∧ star v ⬝ᵥ x.gram y f τ *ᵥ v = star u ⬝ᵥ x.gram y F τ *ᵥ u := by sorry
