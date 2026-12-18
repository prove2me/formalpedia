-- Prove2me | Theorems.hex_8e.hex_a5.Thm_GlobalTheory_T_finite_norm_bounded_mbar
-- name    : GlobalTheory.T.finite_norm_bounded_mbar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:59:27.050994+00:00
-- url     : https://prove2.me/theorems/8ea55b4b-fc67-5549-9bf9-d2492534d3b3
-- title:
--   T: finite norm bounded mbar
-- statement:
--   The T construction uses the finite norm bounded mbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormBoundedMbarStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormBoundedMbarStatement.lean#L10-L11

import Mathlib
import Definitions.hex_76.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbar
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_06.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbarStatement
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_norm_bounded_mbar : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw) (k : s.Comp), ∃ cX : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ, (Function.support cX).Finite ∧ ∀ r : ℚ, 0 < r → ∀ τ : ℕ, 1 ≤ τ → ∀ f ∈ (mbarOf P B (wtR L u) r k).secs τ, ∀ v e y, finN Φ k (τ • u) v e y f ≤ (mbarOf P B (wtR L u) r k).nrmFin v τ f e y * Real.exp (τ * (r * cX v + htLog κ B v * l1 u)) := by sorry
