-- Prove2me | Theorems.hex_6e.hex_2f.Thm_GlobalTheory_SupFull_exists_smul_short_nonneg
-- name    : GlobalTheory.SupFull.exists_smul_short_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:11.257064+00:00
-- url     : https://prove2.me/theorems/6e2f8b3b-829a-5d2b-974f-d7d183e217ae
-- title:
--   Sup Full: exists smul short nonneg
-- statement:
--   The Sup Full construction uses the exists smul short nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulShortNonneg.lean#L268-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulShortNonneg.lean#L268-L372

import Mathlib
import Definitions.hex_4d.hex_2d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_VdHLeNatAbs
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.SupFull
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShortBound

theorem GlobalTheory.SupFull.exists_smul_short_nonneg (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (hlev : d.IsLev)
    (hnab : ∃ _ : StarRing (𝓞 D.host.E), IsNab d.Xo₂ d.c₂ d.nab₂)
    (hroot : ∀ (k : Type) [Field k] [Algebra d.c₂.F k] (y₂ : FrPt d.Xo₂ d.c₂ k), evR d.Xo₂ d.c₂ d.cδ y₂ ^ 1 = 1)
    (hsf : Squarefree d.l₂.M) (hph : ∃ ph ψ x₀, d.PhiPin ph ψ x₀) (nab : NabV Xo c) (bad nV : ℕ)
    (w : (D.host.E →+* ℂ) × ℕ → ℕ) (g : Rul Xo c) (hg : g ∈ shortGen Xo c nab bad nV w n d) :
    ∃ s : c.F, s ≠ 0 ∧ ∀ la, ∀ v ∈ valSet Xo c (algCls Xo c) la, 0 ≤ v (s • g) := by sorry
