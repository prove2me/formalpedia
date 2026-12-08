-- Prove2me | Theorems.hex_78.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_frames_pure
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_pure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:35:26.804472+00:00
-- url     : https://prove2.me/theorems/78a473e1-00c6-52f7-bcae-b1333a4f9f6a
-- title:
--   Frm: frames pure
-- statement:
--   The Frm construction uses the frames pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeRegular.lean#L56-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeRegular.lean#L56-L219

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_16.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegularStatement
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Definitions.hex_46.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfMatrixIdentityStatement
import Definitions.hex_c5.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProductStatement
import Definitions.hex_22.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinorsStatement
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactorsStatement
import Definitions.hex_98.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPowStatement
import Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_pure (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
    (R : Subring Ω)
    (c : ∀ k : NonPluckerBlocks (blkF Ψ p q K₀), baseIdx (idx (p := p) (q := q) J₀ n) (blkF Ψ p q K₀) k)
    (hc0 : ∀ k, xb A x₀ ⟨k, c k⟩ ≠ 0) (hrat : ∀ k i, xb A x₀ ⟨k, i⟩ / xb A x₀ ⟨k, c k⟩ ∈ R)
    (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
    (B : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (n s)) Ω) (hT : ∀ s, (Ts s).det ≠ 0)
    (hAT : ∀ s, A s * Ts s = (xcOf x₀ c ^ m s) • C s) (hBC : ∀ s, B s * C s = 1)
    (hC : ∀ s j l, C s j l ∈ R) (hB : ∀ s l j, B s l j ∈ R) :
    ∃ F : FrameData (idx (p := p) (q := q) J₀ n) Ψ (p + q) Ω (blkF Ψ p q K₀), F.c = c ∧
      ((∀ τ, IsBlockDiag p (F.T τ) ∧ (F.T τ).det ≠ 0) ∧
      (∀ r k, blkF Ψ p q K₀ r = some k → ∀ (i : idx J₀ n k) (h : Matrix (Fin (p + q)) (Fin (p + q)) Ω),
        IsBlockDiag p h →
        detFac p r.2 (F.T r.1) * ∑ I, coefF A ⟨k, i⟩ I * minorIJ (F.T r.1 * h) I (stepCols (p + q) p r.2) =
          (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * ∑ I, F.u ⟨k, i⟩ I * minorIJ h I (stepCols (p + q) p r.2)) ∧
      (∀ r k, blkF Ψ p q K₀ r = some k → ∀ I I', IsStepRows (p + q) p r.2 I → IsStepRows (p + q) p r.2 I' →
        ∑ i : idx J₀ n k, F.u' I ⟨k, i⟩ * F.u ⟨k, i⟩ I' = if I = I' then 1 else 0) ∧
      ∀ r, blkF Ψ p q K₀ r = none →
        detFac p r.2 (F.T r.1) * 1 = (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * F.υ r) ∧
      (∀ r I, F.u r I ∈ R ∧ F.u' I r ∈ R) ∧
      ∀ r, blkF Ψ p q K₀ r = none → F.υ r ≠ 0 ∧ F.υ r ∈ R ∧ (F.υ r)⁻¹ ∈ R := by sorry
