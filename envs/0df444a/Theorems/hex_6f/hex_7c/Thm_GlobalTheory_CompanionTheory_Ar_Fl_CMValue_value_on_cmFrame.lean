-- Prove2me | Theorems.hex_6f.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Fl_CMValue_value_on_cmFrame
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.CMValue.value_on_cmFrame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:20.941067+00:00
-- url     : https://prove2.me/theorems/6f7ce634-bef6-5caa-90db-a2170c9664e9
-- title:
--   CMValue: value on cm Frame
-- statement:
--   The CMValue construction uses the value on cm Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameOpen.lean#L61-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameOpen.lean#L61-L184

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_9c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrameStatement
import Definitions.hex_2a.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackEigenPeriodStatement
import Definitions.hex_4d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsBaseChangeStatement
import Definitions.hex_e2.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameStatement
import Definitions.hex_9d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveZNeZeroStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofiniteStatement
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.Fl.CMValue.value_on_cmFrame : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Z : ∀ b : Bool, Curve0 H (sgnRt H b)) (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (X : CMPack Z c FU i hP) (x : Fin D.p ⊕ Fin D.q → (FU.Di i).La) (hx : IsPure hP x) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (φ : FrameFn Xo c) (e : Fin D.p ⊕ Fin D.q → (FU.Di i).La) (ρ : ℂ) (T : Matrix (Fin D.p ⊕ Fin D.q) (Fin D.p ⊕ Fin D.q) E) (v : Vecs X.y D.p) (w : Vecs X.y D.q), IsTypeFn H D.p D.q ty → τ (H.rt : E) = H.rt0 → (∀ P (y : Sp ℂ ⟶ Xo.XF c), IsPeriod (FU.Di i) ty P → under y = FU.u i P → y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → Set.range y ⊆ U) → IsLineFn U τ φ → LinearIndependent (𝓞 E) e → IsConstMul U τ φ FU i e ρ → LinearIndependent (𝓞 E) x → IsTransition (FU.Di i) x e T → X.IsCMFrame τ hx v w → IsFramed U τ X.β X.y v w ∧ ((φ X.K X.y v w : X.K) : ℂ) * τ T.det * (Z true).z ^ D.p = ρ * (Z false).z ^ D.q * τ (gramE (FU.Di i) (x ∘ Sum.inr)).det := by sorry
