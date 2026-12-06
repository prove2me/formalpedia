-- Prove2me | Theorems.hex_66.hex_e1.Thm_GlobalTheory_VanishNonEll_orbK_eq_zero_of_not_regIrr
-- name    : GlobalTheory.VanishNonEll.orbK_eq_zero_of_not_regIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:35.65614+00:00
-- url     : https://prove2.me/theorems/66e16eaf-11b3-52b8-b0e3-31eca5b8a370
-- title:
--   Vanish Non Ell: orb K eq zero of not reg Irr
-- statement:
--   The Vanish Non Ell construction uses the orb K eq zero of not reg Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L223-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L223-L264

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd

theorem GlobalTheory.VanishNonEll.orbK_eq_zero_of_not_regIrr : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (k₀ : Type) [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀] [MeasurableSpace k₀] [BorelSpace k₀] [Algebra G.F k₀] (ι₀ : G.C →ₐ[G.F] Matrix (Fin G.n) (Fin G.n) k₀) (k₁ : Type) [Field k₁] [Algebra G.F k₁] (ι₁ : G.C →ₐ[G.F] Matrix (Fin G.n) (Fin G.n) k₁) (H' : Type) [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H'] (e : G.GAf × Gr G 1 ≃* GL (Fin G.n) k₀ × H') (π₁ : G.GAf × Gr G 1 →* GL (Fin G.n) k₁),
  (∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), (((e (B.embAt x t hx y)).1 : GL (Fin G.n) k₀) : Matrix (Fin G.n) (Fin G.n) k₀).charpoly = (ι₀ ((y.1.1 : G.Cˣ) : G.C)).charpoly ∧ ((π₁ (B.embAt x t hx y) : GL (Fin G.n) k₁) : Matrix (Fin G.n) (Fin G.n) k₁).charpoly = (ι₁ ((y.1.1 : G.Cˣ) : G.C)).charpoly) →
  ∀ (L : G.Level) (K' : Subgroup (Gr G 1)) (K₀ : Subgroup (GL (Fin G.n) k₀)) (K'' : Subgroup H'), IsOpen (K₀ : Set (GL (Fin G.n) k₀)) → IsCompact (K₀ : Set (GL (Fin G.n) k₀)) → IsOpen (K'' : Set H') → IsCompact (K'' : Set H') →
  (L.K.toSubgroup.prod K').map e.toMonoidHom = K₀.prod K'' →
  ∀ (f₀ : GL (Fin G.n) k₀ → ℂ) (f'' : H' → ℂ) (f : G.GAf → ℂ) (f' : Gr G 1 → ℂ),
  (∀ h : G.GAf × Gr G 1, f h.1 * f' h.2 = f₀ (e h).1 * f'' (e h).2) →
  (∀ h : G.GAf × Gr G 1, f h.1 * f' h.2 ≠ 0 → ((π₁ h : GL (Fin G.n) k₁) : Matrix (Fin G.n) (Fin G.n) k₁).charpoly.Separable) →
  IsLocallyConstant f₀ → HasCompactSupport f₀ → (∀ (a b : ℕ) (ε : Fin G.n ≃ Fin a ⊕ Fin b), 0 < a → 0 < b → ∀ (μ : Measure (Fin a → Fin b → k₀)), μ.IsAddHaarMeasure →
    ∀ u : (Fin a → Fin b → k₀) → GL (Fin G.n) k₀,
      (∀ X, (u X : Matrix (Fin G.n) (Fin G.n) k₀) = Matrix.reindex ε.symm ε.symm (Matrix.fromBlocks 1 (Matrix.of X) 0 1)) →
      ∀ g h : GL (Fin G.n) k₀, ∫ X, f₀ (g * (h⁻¹ * u X * h)) ∂μ = 0) →
  (∀ k ∈ K₀, ∀ k' ∈ K₀, ∀ g, f₀ (k * g * k') = f₀ g) → (∀ k ∈ K'', ∀ z, f'' (k⁻¹ * z * k) = f'' z) →
  (∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).natDegree = G.n → (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).Separable → ∀ s ∈ GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2, GlobalTheory.LKCount.vol (GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2 ⊓ K'') ((GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2 ⊓ K'').map (MulAut.conj s).toMonoidHom) = 1) →
  ∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), ¬ RegIrr G ((y.1.1 : G.Cˣ) : G.C) →
    GlobalTheory.LKCount.orbK (MonoidHom.id _) (L.K.toSubgroup.prod K') (B.embAt x t hx y) (fun h => f h.1 * f' h.2) = 0 := by sorry
