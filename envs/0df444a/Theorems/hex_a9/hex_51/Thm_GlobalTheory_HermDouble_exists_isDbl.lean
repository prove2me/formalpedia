-- Prove2me | Theorems.hex_a9.hex_51.Thm_GlobalTheory_HermDouble_exists_isDbl
-- name    : GlobalTheory.HermDouble.exists_isDbl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:18.101483+00:00
-- url     : https://prove2.me/theorems/a95120ef-e687-5950-af8f-700442a3b864
-- title:
--   Herm Double: exists is Dbl
-- statement:
--   The Herm Double construction uses the exists is Dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoublingOfHermitianSpace.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoublingOfHermitianSpace.lean#L30-L41

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_a0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpace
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.HermDouble

theorem GlobalTheory.HermDouble.exists_isDbl : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' →
    ∃ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ := by sorry
