-- Prove2me | Theorems.hex_4c.hex_73.Thm_GlobalTheory_T_local_functional_triple_translate_equivariant
-- name    : GlobalTheory.T.local_functional_triple_translate_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:29:39.31766+00:00
-- url     : https://prove2.me/theorems/4c732e3a-63e4-5e4a-9f28-722e5042c3fc
-- title:
--   T: local functional triple translate equivariant
-- statement:
--   The T construction uses the local functional triple translate equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFunctionalTripleTranslateEquivariant.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFunctionalTripleTranslateEquivariant.lean#L17-L31

import Mathlib
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_e8.hex_57.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SplitLin
import Definitions.hex_f9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleTranslateEquivariant
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section

theorem GlobalTheory.T.local_functional_triple_translate_equivariant : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ v, X.Good v → ∀ (t : E →ₐ[F] Fv F v) (ι₀ : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a') (Fin (a + a') ) (Fv F v) → ℂ)), G.M'.IsLinBar B.ψ t 1 1 ι₀ →
  ∀ h ∈ UAt σ G.W (evFin F v), ∀ h₀ : GL (Fin (a + a')) (Fv F v), (mat h).map (piW t) = h₀.1 → ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v),
    (∃ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (1, h)) φ φ₁) ∧ ∀ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (1, h)) φ φ₁ →
      ι₀ φ₁ = ((chrW X.α t (GlobalTheory.SplitFlip.gdet h₀) : ℂ) * GlobalTheory.SplitFlip.apow (GlobalTheory.SplitFlip.gdet h₀) ((a' : ℂ) / 2)) •
        fun Y => ι₀ φ (Y * h₀.1) := by sorry
