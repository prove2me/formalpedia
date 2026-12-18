-- Prove2me | Theorems.hex_9b.hex_b8.Thm_GlobalTheory_T_cotangent_rank_eq_omega_rank
-- name    : GlobalTheory.T.cotangent_rank_eq_omega_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:44:16.047013+00:00
-- url     : https://prove2.me/theorems/9bb801c0-2f5e-5bf1-86bb-3138fade4a9a
-- title:
--   T: cotangent rank eq omega rank
-- statement:
--   The T construction uses the cotangent rank eq omega rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentRankEqOmegaRankStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentRankEqOmegaRankStatement.lean#L16-L17

import Mathlib
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentRankEqOmegaRank
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentRankEqOmegaRankStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cotangent_rank_eq_omega_rank : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (GG : PDivGroup p R) (θ : TorsionMap A GG) (c : Pdiv.omega A →ₗ[R] GG.omega), θ.IsOmega c → ∀ (k : Type) [Field k] [Algebra R k] [CharP k p], Module.finrank k (k ⊗[R] Cot R (GG.A 1)) = Module.finrank k (k ⊗[R] Pdiv.omega A) := by sorry
