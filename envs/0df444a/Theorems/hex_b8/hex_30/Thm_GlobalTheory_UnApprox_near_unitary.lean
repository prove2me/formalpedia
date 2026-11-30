-- Prove2me | Theorems.hex_b8.hex_30.Thm_GlobalTheory_UnApprox_near_unitary
-- name    : GlobalTheory.UnApprox.near_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:51.984231+00:00
-- url     : https://prove2.me/theorems/b83047d3-ab8e-5ce7-b7df-87b48b624b8c
-- title:
--   Un Approx: near unitary
-- statement:
--   The Un Approx construction uses the near unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L101-L106

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]

theorem GlobalTheory.UnApprox.near_unitary {G : Matrix (Fin r) (Fin r) K} (hG : Gᴴ = G) (hd : G.det ≠ 0)
    (A : Matrix (Fin r) (Fin r) K) (e : K) : near G A e * G * (near G A e)ᴴ = G := by sorry
