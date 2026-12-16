-- Prove2me | Theorems.hex_4b.hex_a4.Thm_GlobalTheory_ShFam_PerDet_perVal_eq_horizGen
-- name    : GlobalTheory.ShFam.PerDet.perVal_eq_horizGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:32:11.644644+00:00
-- url     : https://prove2.me/theorems/4ba4d632-6278-5bf9-b495-6bb79a961382
-- title:
--   Per Det: per Val eq horiz Gen
-- statement:
--   The Per Det construction uses the per Val eq horiz Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L145-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L145-L200

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerDet

theorem GlobalTheory.ShFam.PerDet.perVal_eq_horizGen : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (X : Data E r) (Di : Datum H) (τ : E →+* ℂ) (hτ : Formalism.L2.PjFree.relab c σ τ ∈ X.Ψ) (φ : Di.La ≃ₗ[𝓞 E] X.Λ) (x : Idx Dw τ → Di.La) (hm : Matrix (Idx Dw τ) (Idx Dw τ) E), r = Dw.p + Dw.q → X.p0 = Dw.q → τ (H.rt : E) = H.rt0 → (∀ ρ : E →+* ℂ, Formalism.L2.PjFree.relab c σ ρ ∈ X.Ψ ↔ ρ (H.rt : E) = H.rt0) → (∀ a b, ((Di.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b))) → IsPerBasis Di x hm → ∃ b : ℂ, b ≠ 0 ∧ ∀ y ∈ X.dom, ∀ Q : Di.La →+ (Letter Dw → ℂ), (∀ v (z : Letter Dw), Q v z = Formalism.L2.PjFree.perFr X y (φ v : Fin r → E) (Formalism.L2.PjFree.relab c σ z.1) z.2) → perVal c σ τ x hm Q = b * GlobalTheory.FlatLine.horizGen ⟨_, hτ⟩ y := by sorry
