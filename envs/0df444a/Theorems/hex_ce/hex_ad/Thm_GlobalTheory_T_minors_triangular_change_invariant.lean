-- Prove2me | Theorems.hex_ce.hex_ad.Thm_GlobalTheory_T_minors_triangular_change_invariant
-- name    : GlobalTheory.T.minors_triangular_change_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:31:09.663996+00:00
-- url     : https://prove2.me/theorems/ceadf037-a02a-536b-870a-b15935864d3d
-- title:
--   T: minors triangular change invariant
-- statement:
--   The T construction uses the minors triangular change invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsTriangularChangeInvariantStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsTriangularChangeInvariantStatement.lean#L11-L12

import Mathlib
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_09.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariantStatement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minors_triangular_change_invariant : ∀ {K : Type} [Field K] {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) K) (Tm : Matrix (Fin g) (Fin g) K), Tm.BlockTriangular id → (∀ i, Tm i i ≠ 0) → ∀ (σ : ∀ k : ℕ, Fin k → Fin (g + g)), (∀ (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)), minorAt H k hk τ = minorAt (H * Tm⁻¹) k hk τ * ∏ i : Fin k, Tm (Fin.castLE hk i) (Fin.castLE hk i)) ∧ cramerCol H σ = cramerCol (H * Tm⁻¹) σ ∧ ((∀ (k : ℕ) (hk : k ≤ g), minorAt (H * Tm⁻¹) k hk (σ k) ≠ 0) → ∀ i : Fin g, (frameC H σ i : K) = Tm i i * minorAt (H * Tm⁻¹) ((i : ℕ) + 1) i.2 (σ ((i : ℕ) + 1)) / minorAt (H * Tm⁻¹) i i.2.le (σ i)) := by sorry
