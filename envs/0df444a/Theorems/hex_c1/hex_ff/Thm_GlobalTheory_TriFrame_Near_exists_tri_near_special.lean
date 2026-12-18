-- Prove2me | Theorems.hex_c1.hex_ff.Thm_GlobalTheory_TriFrame_Near_exists_tri_near_special
-- name    : GlobalTheory.TriFrame.Near.exists_tri_near_special
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:07:48.232484+00:00
-- url     : https://prove2.me/theorems/c1ffe992-55b4-5f62-864f-17f1c911eb77
-- title:
--   Near: exists tri near special
-- statement:
--   The Near construction uses the exists tri near special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralityFromCompletePoints.lean#L50-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralityFromCompletePoints.lean#L50-L177

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_eb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntriesStatement
import Definitions.hex_ea.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbeddingStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePoints
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.TriFrame GlobalTheory.TriFrame.Near

theorem GlobalTheory.TriFrame.Near.exists_tri_near_special : ∀ (p : ℕ), p.Prime → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O], (p : O) ∈ maximalIdeal O → Cardinal.mk O ≤ Cardinal.continuum → ∀ (B : Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (A V : B.X.Opens) (x : B.X), genericPoint B.X ∈ A → x ∈ V → x ∉ B.gen → ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) Γ(B.X, V ⊓ A)) (ρ : Fin r → Γ(B.X, V ⊓ A)), (∀ (C : SCF p) (w : Sp ↥(intO ↥C.S) ⟶ B.X), ⊤ ≤ w ⁻¹ᵁ V → ⊤ ≤ (spMap (intO ↥C.S).subtype ≫ w) ⁻¹ᵁ A → ∀ i, ‖valF (spMap (intO ↥C.S).subtype ≫ w) (V ⊓ A) (ρ i)‖ * matNorm (M.map (valF (spMap (intO ↥C.S).subtype ≫ w) (V ⊓ A))) i = 1) → ∃ (V' : B.X.Opens) (h : V' ≤ V) (P : GL (Fin r) Γ(B.X, V')), x ∈ V' ∧ (∀ l j, j < l → ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ A ≤ V')) * M.map (resG B.X (inf_le_inf_right A h))) l j = 0) ∧ ∀ j, ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ A ≤ V')) * M.map (resG B.X (inf_le_inf_right A h))) j j * resG B.X (inf_le_inf_right A h) (ρ j) = 1 := by sorry
