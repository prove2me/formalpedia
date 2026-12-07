-- Prove2me | Theorems.hex_81.hex_63.Thm_GlobalTheory_LeviHC_RelCentre_filtB_ad
-- name    : GlobalTheory.LeviHC.RelCentre.filtB_ad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:29.350346+00:00
-- url     : https://prove2.me/theorems/816392a8-2f80-5826-a943-f9a7fce629d0
-- title:
--   Rel Centre: filt B ad
-- statement:
--   The Rel Centre construction uses the filt B ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L67-L77

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open Matrix GlobalTheory.SmoothForms
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.RelCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {X : Fin n → Fin n → A}

theorem GlobalTheory.LeviHC.RelCentre.filtB_ad (hX : Formalism.REAL.GlRel X) {B : Subalgebra ℂ A} (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j) (d : ℕ)
    (a c : Fin n) {y : A} (hy : y ∈ filt X d * Subalgebra.toSubmodule B) :
    X a c * y - y * X a c ∈ filt X d * Subalgebra.toSubmodule B := by sorry
