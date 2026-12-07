-- Prove2me | Theorems.hex_ca.hex_d1.Thm_GlobalTheory_ThK_TorusCentre_mat_ext_of_decomp
-- name    : GlobalTheory.ThK.TorusCentre.mat_ext_of_decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:12:29.548799+00:00
-- url     : https://prove2.me/theorems/cad11ecd-2171-5a42-8679-c4707d6ab126
-- title:
--   Torus Centre: mat ext of decomp
-- statement:
--   The Torus Centre construction uses the mat ext of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L183-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L183-L192

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [CommRing R] {d d₁ : ℕ} {I : Matrix (Fin d) (Fin d₁) R} {X Y : Fin d → R}

theorem GlobalTheory.ThK.TorusCentre.mat_ext_of_decomp (h : ∀ v : Fin d → R, ∃ (u : Fin d₁ → R) (a b : R), v = I *ᵥ u + a • X + b • Y)
    {A C : Matrix (Fin d) (Fin d) R} (hι : ∀ u, A *ᵥ (I *ᵥ u) = C *ᵥ (I *ᵥ u)) (hx : A *ᵥ X = C *ᵥ X)
    (hy : A *ᵥ Y = C *ᵥ Y) : A = C := by sorry
