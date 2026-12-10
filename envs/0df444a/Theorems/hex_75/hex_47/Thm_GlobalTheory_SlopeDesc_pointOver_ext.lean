-- Prove2me | Theorems.hex_75.hex_47.Thm_GlobalTheory_SlopeDesc_pointOver_ext
-- name    : GlobalTheory.SlopeDesc.pointOver_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:45:25.53736+00:00
-- url     : https://prove2.me/theorems/7547ebdc-ece2-5590-afbf-0b3a7d02a851
-- title:
--   Slope Desc: point Over ext
-- statement:
--   The Slope Desc construction uses the point Over ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L119-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L119-L162

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVFibre
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SlopeDesc
open ReciprocityTheory.ChartRestriction.G.Out
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)

theorem GlobalTheory.SlopeDesc.pointOver_ext {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
    [Algebra O C] [StarRing (𝓞 E)] {P : Point p v O (𝓞 E)} {V F V' F' : Type} [CommRing V] [Field F] [Algebra V F]
    [CommRing V'] [Field F'] [Algebra V' F'] {x₀ : Sp F ⟶ Xo.X} {k : F →+* C} {kO : V →+* O}
    {ψ : P.A.A.left ⟶ Xo.univ.t.G.left} (h : PointOver P x₀ k kO ψ) (iT : F →+* F') (φ : V →+* V') (k' : F' →+* C)
    (kO' : V' →+* O) (h1 : ∀ a, algebraMap V' F' (φ a) = iT (algebraMap V F a)) (h2 : ∀ a, k' (iT a) = k a)
    (h3 : ∀ a, algebraMap O C (kO' a) = k' (algebraMap V' F' a)) : PointOver P (spMap iT ≫ x₀) k' kO' ψ := by sorry
