-- Prove2me | Theorems.hex_d5.hex_fa.Thm_GlobalTheory_CovHt_Link_hodge_le_exp_nrmInf
-- name    : GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:00:07.668485+00:00
-- url     : https://prove2.me/theorems/d5faf8ec-0653-5986-99d7-6abdba3759d6
-- title:
--   Link: hodge le exp nrm Inf
-- statement:
--   The Link construction uses the hodge le exp nrm Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteNormSqExponentialBound.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteNormSqExponentialBound.lean#L12-L24

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGapStatement
import Definitions.hex_d4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxGapLeConstMul
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBound
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf : Hypotheses2 → HypothesesH → RegSt → ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s) (P : Mean4O.PolOf x O.Φ), O.CoreWith x P → 2 < D.R.f * (O.N - 1) → ∀ u : AllWt.Weight O.S.Dw, (∀ τ, StrictAnti (u τ)) → ∀ B : ℝ, 2 ≤ B → ∀ k : O.s.Comp, ∃ C : ℝ, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ τ : ℕ, 1 ≤ τ → ∀ f ∈ (mbarOf P B (wtR O.L u) r k).secs τ, ∀ (σ : D.what₂.LL →+* ℂ), ∀ y ∈ offBd O.Φ k σ, infSq O.Φ k x (τ • u) σ f y ≤ (Real.exp (C * r * τ) * (mbarOf P B (wtR O.L u) r k).nrmInf σ τ f y) ^ 2 := by sorry
