-- Prove2me | Theorems.hex_cc.hex_68.Thm_GlobalTheory_T_thetaImmersion_points_agree_near_of_equal_ratios
-- name    : GlobalTheory.T.thetaImmersion_points_agree_near_of_equal_ratios
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:47:20.511142+00:00
-- url     : https://prove2.me/theorems/cc68c595-8e80-5438-aa9b-e18311fbf801
-- title:
--   T: theta Immersion points agree near of equal ratios
-- statement:
--   The T construction uses the theta Immersion points agree near of equal ratios property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaImmersionPointsAgreeNearOfEqualRatiosStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaImmersionPointsAgreeNearOfEqualRatiosStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaImmersionPointsAgreeNearOfEqualRatios
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_02.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaImmersionPointsAgreeNearOfEqualRatiosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaImmersion_points_agree_near_of_equal_ratios : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (Y : Ext D) (k N : ℕ) (τ : Fin (N + 1) → SecK D.P.L Y.q.left k) (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤), IsImmersion (GlobalTheory.ProjSpace.toProj Y.H.hom τ hτ) → ∀ (T : Over (Sp R)) (y y' : T ⟶ Y.H) (z : T.left) (J : (T.left ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L z J → (∀ j l : Fin (N + 1), sval (τ j) y.left z J * sval (τ l) y'.left z J = sval (τ l) y.left z J * sval (τ j) y'.left z J) → ∃ W : T.left.Opens, z ∈ W ∧ W.ι ≫ y.left = W.ι ≫ y'.left := by sorry
