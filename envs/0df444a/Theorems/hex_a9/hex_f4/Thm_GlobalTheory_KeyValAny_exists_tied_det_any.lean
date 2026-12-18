-- Prove2me | Theorems.hex_a9.hex_f4.Thm_GlobalTheory_KeyValAny_exists_tied_det_any
-- name    : GlobalTheory.KeyValAny.exists_tied_det_any
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:03:16.861896+00:00
-- url     : https://prove2.me/theorems/a9f4e6c1-b86a-560a-bc71-5dc8eb4cfefa
-- title:
--   Key Val Any: exists tied det any
-- statement:
--   The Key Val Any construction uses the exists tied det any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleValuationNonnegIntegralFramedPoint.lean#L110-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleValuationNonnegIntegralFramedPoint.lean#L110-L165

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_db.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleIsUnitAtBadLevelPlaceStatement
import Definitions.hex_5f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValuationNonnegIntegralFramedPoint
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KeyValAny
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyIntegralVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.KeyValAny.exists_tied_det_any {κ : KeyRule} (hκ : IsKeyRule κ) (hpq : 1 ≤ Dw.p + Dw.q)
    {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    {la : HeightOneSpectrum (𝓞 c.F)} {T : CDVR} {io : c.F →+* T.Fr} {r : ℕ} (ho : OverLa la T.V io r)
    (τ' : (E →+* ℂ) → (𝓞 E →+* T.V)) (hτ : ∀ τ a, algebraMap T.V T.Fr (τ' τ a) = io (embK c τ a))
    (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (hy : Integral T io y) :
    letI := io.toAlgebra
    ∃ (Φ : FibKey Xo T.Fr y.x) (A : 𝓞 E →+* Matrix (Fin g) (Fin g) T.V)
      (U : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin g → T.V) (u : T.Vˣ), Tied e y.s y.u Φ ∧
      (∀ τ (x : Fin g → T.V), (∀ a, (A a).mulVec x = τ' τ a • x) →
        ∃ cf : Fin (Dw.mult τ) → T.V, x = ∑ k, cf k • U τ k) ∧
      (∀ τ k a, (A a).mulVec (U τ k) = τ' τ a • U τ k) ∧
      (κ T.Fr Φ.key : T.Fr) =
        algebraMap T.V T.Fr ((Matrix.of fun j k => U (e j).1 (e j).2 k).det ^ 4 * (u : T.V)) := by sorry
