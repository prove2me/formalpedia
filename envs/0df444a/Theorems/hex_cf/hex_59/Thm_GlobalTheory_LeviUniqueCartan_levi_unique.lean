-- Prove2me | Theorems.hex_cf.hex_59.Thm_GlobalTheory_LeviUniqueCartan_levi_unique
-- name    : GlobalTheory.LeviUniqueCartan.levi_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:46:42.559404+00:00
-- url     : https://prove2.me/theorems/cf595b85-18c4-51b8-bf4d-da03a1b751eb
-- title:
--   Levi Unique Cartan: levi unique
-- statement:
--   The Levi Unique Cartan construction uses the levi unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviIsoPlaneUnique.lean#L62-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviIsoPlaneUnique.lean#L62-L118

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviUniqueCartan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n' : ℕ}

theorem GlobalTheory.LeviUniqueCartan.levi_unique {σ : E →ₐ[F] E} (B : Base F E) {n n₁ : ℕ} (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁)
    (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (Y.J j i) = -Y.J i j) (hP : IsIsoPlane σ B H Y Y₁)
    (t : (AE F E)ˣ) (h₁ : UA σ Y₁.J) (m m' : UA σ Y.J)
    (hm : IsLevi (W₁ := Y₁) H t h₁ m) (hm' : IsLevi (W₁ := Y₁) H t h₁ m') : m = m' := by sorry
