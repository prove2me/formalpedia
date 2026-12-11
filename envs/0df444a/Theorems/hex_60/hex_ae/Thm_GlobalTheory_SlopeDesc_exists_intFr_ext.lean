-- Prove2me | Theorems.hex_60.hex_ae.Thm_GlobalTheory_SlopeDesc_exists_intFr_ext
-- name    : GlobalTheory.SlopeDesc.exists_intFr_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:00.489421+00:00
-- url     : https://prove2.me/theorems/60aeb2df-ee59-538d-a4eb-8d9535991c75
-- title:
--   Slope Desc: exists int Fr ext
-- statement:
--   The Slope Desc construction uses the exists int Fr ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L164-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValLeOneOfIsIntegral.lean#L164-L195

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVFibre
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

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

theorem GlobalTheory.SlopeDesc.exists_intFr_ext {C O : Type} [Field C] [CharZero C] {v : Valuation C ℝ≥0} [CommRing O] [Algebra O C]
    (hv : v.Integers O) [Algebra c.F C] [Algebra c'.F C] (hs : AlgOver c c' hle C) {T : CDVR} {io : c.F →+* T.Fr}
    (y₀ : IntFr Xo c T io) (hy : y₀.IsAlg) (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] C) (kO : T.V →+* O)
    (hk : ∀ a, algebraMap O C (kO a) = k (algebraMap T.V T.Fr a)) {la : HeightOneSpectrum (𝓞 c.F)} {e : ℕ}
    (ho : OverLa la T.V io e) :
    ∃ (T' : CDVR) (io' : c'.F →+* T'.Fr) (y₀' : IntFr Xo c' T' io') (k' : letI := io'.toAlgebra; T'.Fr →ₐ[c'.F] C)
      (kO' : T'.V →+* O) (la' : HeightOneSpectrum (𝓞 c'.F)) (e' : ℕ) (iT : T.Fr →+* T'.Fr) (φ : T.V →+* T'.V),
      y₀'.IsAlg ∧ OverLa la' T'.V io' e' ∧ (∀ q : ℕ, q ≠ 0 → ((q : 𝓞 c'.F) ∈ la'.asIdeal ↔ (q : 𝓞 c.F) ∈ la.asIdeal)) ∧
      (∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a)) ∧ (∀ a, k' (iT a) = k a) ∧
      (∀ a, algebraMap O C (kO' a) = k' (algebraMap T'.V T'.Fr a)) ∧
      (letI := io.toAlgebra; letI := io'.toAlgebra; y₀'.1.x = spMap iT ≫ y₀.1.x ∧
        ∀ z : FrPt Xo c C, FrMap k y₀.1 z → FrMap k' y₀'.1 (z.ext hle hs)) := by sorry
