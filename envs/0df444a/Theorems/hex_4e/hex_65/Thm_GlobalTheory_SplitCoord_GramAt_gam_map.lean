-- Prove2me | Theorems.hex_4e.hex_65.Thm_GlobalTheory_SplitCoord_GramAt_gam_map
-- name    : GlobalTheory.SplitCoord.GramAt.gam_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:28.910475+00:00
-- url     : https://prove2.me/theorems/4e650371-c611-5bcb-af9f-1913d39a620e
-- title:
--   Gram At: gam map
-- statement:
--   The Gram At construction uses the gam map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L79-L82

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n m : ℕ} {W : Spc F E n} {W₁ : Spc F E m}
  {H : Plane E n m} {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B W W₁ i₀ i₁) (hJ : ∀ i j, σ (W.J j i) = -W.J i j)
include hH
include hσ hJ
omit hσ hH hJ

theorem GlobalTheory.SplitCoord.GramAt.gam_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) {m n : ℕ} (e : Ix m ≃ Fin n)
    (K : Matrix (Fin m) (Fin m) R) : gam e (K.map f) = (gam e K).map f := by sorry
