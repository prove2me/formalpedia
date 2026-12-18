-- Prove2me | Theorems.hex_64.hex_9e.Thm_GlobalTheory_FlatConj_flat_conj
-- name    : GlobalTheory.FlatConj.flat_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:20:08.614079+00:00
-- url     : https://prove2.me/theorems/649e7d40-f73d-57ad-b917-ba01a64d1905
-- title:
--   Flat Conj: flat conj
-- statement:
--   The Flat Conj construction uses the flat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeChoiceFlatScalarConjTwist.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeChoiceFlatScalarConjTwist.lean#L20-L54

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f8.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateTuplesConjugateResidueLevels
import Definitions.hex_a9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexMatrixGaussSumNormIntegralGalois
import Definitions.hex_e4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeChoiceFlatVectorFactoredFormStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_1c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdVal
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeChoiceFlatScalarConjTwist
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 4000000

theorem GlobalTheory.FlatConj.flat_conj : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), GlobalTheory.Hk3.Core R F → QGuard R → ∀ (i : Fin D.R.m) (τ : ℂ ≃+* ℂ) (t t' : T0), VStd D i → FixBase T R i τ → ConjTup R τ t t' → ∀ f f', IsFlatVec R i t f → IsFlatVec R i t' f' → ∃ (z : GA D (Vc D i)) (c c' : ℂ) (s : (AE D)ˣ), IsCentAt i (R.Q t) z ∧ f = c • R.ωP i t (z, 1) (R.vP i t) ∧ f' = c' • R.ωP i t' (z, 1) (R.vP i t') ∧ c' = ((R.xi t' s : Circle) : ℂ) * τ c := by sorry
