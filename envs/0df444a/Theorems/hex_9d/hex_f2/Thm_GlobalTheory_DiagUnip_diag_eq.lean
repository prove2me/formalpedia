-- Prove2me | Theorems.hex_9d.hex_f2.Thm_GlobalTheory_DiagUnip_diag_eq
-- name    : GlobalTheory.DiagUnip.diag_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:45.341911+00:00
-- url     : https://prove2.me/theorems/9df24086-4be3-543a-b634-5a30fcd04582
-- title:
--   Diag Unip: diag eq
-- statement:
--   The Diag Unip construction uses the diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L25-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L25-L67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPair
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
open GlobalTheory GlobalTheory.DiagUnip
open Matrix

theorem GlobalTheory.DiagUnip.diag_eq {R : Type} [CommRing R] {d d₁ : ℕ} (c : R →+* R) (J : Matrix (Fin d) (Fin d) R) (x y : Fin d → R)
    (I : Matrix (Fin d) (Fin d₁) R) (Mm : Matrix (Fin d) (Fin d) R) (t : Rˣ)
    (hXX : x ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0) (hYY : y ⬝ᵥ J *ᵥ (fun i => c (y i)) = 0)
    (hXY : x ⬝ᵥ J *ᵥ (fun i => c (y i)) = 1) (hyx : y ⬝ᵥ J *ᵥ (fun i => c (x i)) = -1)
    (hu : (J *ᵥ fun i => c (y i)) ᵥ* I = 0) (hw : (J *ᵥ fun i => c (x i)) ᵥ* I = 0)
    (hLx : Mm *ᵥ x = (t : R) • x) (hLy : Mm *ᵥ y = c (↑t⁻¹ : R) • y) (hLι : Mm * I = I)
    (hspan : ∀ k : Fin d, ∃ (a b : R) (w : Fin d₁ → R), (Pi.single k 1 : Fin d → R) = a • x + b • y + I *ᵥ w) :
    Mm * (1 + ((↑t⁻¹ : R) - 1) • vecMulVec x (J *ᵥ fun i => c (y i))) =
      GlobalTheory.DblUnip.diagMat c J x y ((↑t⁻¹ : R) - 1) := by sorry
