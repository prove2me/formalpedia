-- Prove2me | Theorems.hex_a6.hex_11.Thm_GlobalTheory_CompHt_isHTFrameCp_indep
-- name    : GlobalTheory.CompHt.isHTFrameCp_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:58.279332+00:00
-- url     : https://prove2.me/theorems/a611e7c7-f598-5c45-bfd3-ce23ef315c70
-- title:
--   Comp Ht: is HTFrame Cp indep
-- statement:
--   The Comp Ht construction uses the is HTFrame Cp indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagNeZeroOfLinearIndependent.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagNeZeroOfLinearIndependent.lean#L87-L96

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_34.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagNeZeroOfLinearIndependent
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt
attribute [local instance] algPadicInt algPadicField towerPadic factPadic PadicComplexHost.isAdicComplete

theorem GlobalTheory.CompHt.isHTFrameCp_indep : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]] (T : CDVR) (io : c.F →+* T.Fr) (y₀ : IntFr Xo c T io) (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] ℂ_[p]) (y y' : FrPt Xo c ℂ_[p]), IsHTFrameCp p y₀ k y → IsHTFrameCp p y₀ k y' → (∃ t : Ix Dw → ℂ_[p]ˣ, FrBor t y y' ∧ ∀ i, ‖(t i : ℂ_[p])‖ = 1) ∧ ∀ (e : Ix Dw → ℤ), ∀ f ∈ secZ Xo c e, ‖evR Xo c f y‖ = ‖evR Xo c f y'‖ := by sorry
