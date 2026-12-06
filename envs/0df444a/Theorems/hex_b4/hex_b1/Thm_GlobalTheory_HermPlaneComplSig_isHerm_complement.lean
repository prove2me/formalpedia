-- Prove2me | Theorems.hex_b4.hex_b1.Thm_GlobalTheory_HermPlaneComplSig_isHerm_complement
-- name    : GlobalTheory.HermPlaneComplSig.isHerm_complement
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:54:38.411707+00:00
-- url     : https://prove2.me/theorems/b4b14fa0-13fd-5f11-ba8d-70c80e376296
-- title:
--   Herm Plane Compl Sig: is Herm complement
-- statement:
--   The Herm Plane Compl Sig construction uses the is Herm complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermComplement.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermComplement.lean#L11-L21

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_2c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.HermPlaneComplSig

theorem GlobalTheory.HermPlaneComplSig.isHerm_complement : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → 1 ≤ s ∧ Y₁.IsHerm σ B (r - 1) (s - 1) := by sorry
