-- Prove2me | Theorems.hex_73.hex_bc.Thm_GlobalTheory_T_finite_flat_torsion_ker_of_surjective_polAV
-- name    : GlobalTheory.T.finite_flat_torsion_ker_of_surjective_polAV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:36:52.473132+00:00
-- url     : https://prove2.me/theorems/73bc7539-80b3-57b1-873e-7fa2849b7194
-- title:
--   T: finite flat torsion ker of surjective pol AV
-- statement:
--   The T construction uses the finite flat torsion ker of surjective pol AV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsogenyOfSurjectivePolAVStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsogenyOfSurjectivePolAVStatement.lean#L9-L10

import Mathlib
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_79.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAVStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.T.finite_flat_torsion_ker_of_surjective_polAV : ThetaUnifAV → Out.Laws → ∀ (K : Type) [Field K] (σ : K →+* ℂ) (P P' : Out.PolAV (Sp K)) (ψ : P.A ⟶ P'.A), P.g = P'.g → IsMonHom ψ → Surjective ψ.left → IsFinite ψ.left ∧ Flat ψ.left ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ (T : Over (Sp K)) (x : T ⟶ P.A), x ≫ ψ = 1 → x ^ n = 1 := by sorry
