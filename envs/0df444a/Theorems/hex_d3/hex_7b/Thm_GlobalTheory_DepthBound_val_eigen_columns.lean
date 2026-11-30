-- Prove2me | Theorems.hex_d3.hex_7b.Thm_GlobalTheory_DepthBound_val_eigen_columns
-- name    : GlobalTheory.DepthBound.val_eigen_columns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:49:07.526365+00:00
-- url     : https://prove2.me/theorems/d37bf536-1ff2-5641-9300-673e2ba9f7be
-- title:
--   Depth Bound: val eigen columns
-- statement:
--   The Depth Bound construction uses the val eigen columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L170-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L170-L324

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound

theorem GlobalTheory.DepthBound.val_eigen_columns {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] {F : Type} [Field F]
    [CharZero F] [Algebra R F] (v : AddValuation F (WithTop ℚ)) (φ : R →+* TWO.Ov v)
    (hφ : (algebraMap (TWO.Ov v) F).comp φ = algebraMap R F) (B : FB R d O) (h : PS F 2 d) (hh : B.IsCanonGauge F h)
    (w0 a : O) (p k : ℕ) (hp0 : p ≠ 0) (hp : ¬ IsUnit (p : TWO.Ov v)) (hcop : ∃ u u' : O, u * a + u' * star a = 1)
    (ω : PS R 1 d) (hω1 : constantCoeff ω = 1)
    (hω : FB.toK F ω = FB.expS F (ev (n := 1) ![B.actK F a] (B.hL F h w0) - (p : F) • B.hL F h w0))
    {T : Type} [Fintype T] [DecidableEq T] {rk : T → ℕ} (τ : T → O →+* TWO.Ov v)
    (e : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (he : ∀ (c : O) l, (dAct F B c).mulVec (fun i => (e l i : F)) = (τ l.1 c : F) • fun i => (e l i : F))
    (Z : T → Prop) (hZ : ∀ t, Z t → τ t a ∈ Ideal.span {(p : TWO.Ov v)})
    {n : ℕ} (S : Finset (Fin n)) (col : ∀ t, Fin (rk t) → Fin n) (m : ∀ t, Fin (rk t) → ℕ)
    (hS : ∀ t i, Z t → col t i ∈ S) (hm : ∀ t, ¬ Z t → ∀ s, m t s = 0)
    (yy : (Σ t, Fin (rk t)) × Fin n → TWO.Ov v) (f : Fin n → PS (TWO.Ov v) 1 d)
    (hf0 : ∀ b ∈ S, v (constantCoeff (FB.toK F (f b))) = 0)
    (hf : ∀ b ∈ S, ∀ l, Z l.1 → ∀ mo, v (p : F) ≤ v (coeff mo (Dof (B.FK F) (fun i => (e l i : F)) (FB.toK F (f b)) -
      C (yy (l, b) : F) * FB.toK F (f b))))
    (γ ep : ℚ) (hep : v (p : F) = (ep : ℚ))
    (hy : ∀ t, Z t → ∀ s : Fin (rk t), v (((Matrix.of fun a i : Fin (s.val + 1) =>
      yy (⟨t, Fin.castLE s.isLt a⟩, col t (Fin.castLE s.isLt i))).det : TWO.Ov v) : F) ≤ ((s.val + 1) * γ : ℚ))
    (hD : (∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) : ℕ) * γ < ep) :
    v (∑ mo ∈ (minorsP F col m).support, (minorsP F col m).coeff mo * ∏ b ∈ S,
      B.nabVal F h w0 (k * p) (FB.toK F (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
        (MvPolynomial.monomial (colM mo b) 1)) ≤ ((∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) : ℕ) * γ : ℚ) := by sorry
