-- Prove2me | Theorems.hex_ab.hex_8a.Thm_GlobalTheory_LeviHC_RelCentre_exists_filtB
-- name    : GlobalTheory.LeviHC.RelCentre.exists_filtB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:32.113983+00:00
-- url     : https://prove2.me/theorems/ab8a3302-317f-546b-aec5-d430bf6e483b
-- title:
--   Rel Centre: exists filt B
-- statement:
--   The Rel Centre construction uses the exists filt B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L94-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L94-L138

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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

theorem GlobalTheory.LeviHC.RelCentre.exists_filtB {B : Subalgebra ℂ A} (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j) {z : A}
    (hz : z ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2) ⊔ B) :
    ∃ d, z ∈ filt X d * Subalgebra.toSubmodule B := by sorry
