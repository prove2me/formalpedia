-- Prove2me | Theorems.hex_5a.hex_88.Thm_UpperTheory_stalk_matrix_left_inverse
-- name    : UpperTheory.stalk_matrix_left_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:28.152362+00:00
-- url     : https://prove2.me/theorems/5a88bb0e-aa2b-511f-a340-cdc8782fefdc
-- title:
--   Upper Theory: stalk matrix left inverse
-- statement:
--   The Upper Theory construction uses the stalk matrix left inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StalkMatrixLeftInverse.lean#L63-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StalkMatrixLeftInverse.lean#L63-L111

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_9c.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_StalkMatrixLeftInverse
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder

theorem UpperTheory.stalk_matrix_left_inverse :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : GlobalTheory.TrueGeo.Model Y) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ), (∀ y, Δ.IsEqn y (t y)) → ∀ (V : M.X.Opens) (z : M.X), z ∈ V → ∀ (g m : ℕ) (A₀ : Matrix (Fin g) (Fin m) Y.Fn), (∀ y : Y.X, M.j y ∈ V → ∃ (a : Matrix (Fin g) (Fin m) (Y.X.presheaf.stalk y)) (a' : Matrix (Fin m) (Fin g) (Y.X.presheaf.stalk y)) (T : Matrix (Fin m) (Fin m) Y.Fn), a' * a = 1 ∧ A₀ = a.map (toFn y) * T ∧ T.det = t y) → ∃ (N : GlobalTheory.TrueGeo.Model Y) (π : N.X ⟶ M.X) (V' : M.X.Opens), N.j ≫ π = M.j ∧ z ∈ V' ∧ V' ≤ V ∧ ∀ x ∈ π ⁻¹ᵁ V', ∃ (W : N.X.Opens) (hW : ⊤ ≤ (genericPt Y ≫ N.j) ⁻¹ᵁ W) (S : Matrix (Fin g) (Fin m) Γ(N.X, W)) (S' : Matrix (Fin m) (Fin g) Γ(N.X, W)) (T : Matrix (Fin m) (Fin m) Y.Fn), x ∈ W ∧ S' * S = 1 ∧ IsUnit T.det ∧ A₀ = S.map (evalPt _ W hW) * T := by sorry
