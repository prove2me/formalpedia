-- Prove2me | Theorems.hex_79.hex_49.Thm_GlobalTheory_AdelicU_infMat_infProj
-- name    : GlobalTheory.AdelicU.infMat_infProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:12:35.757255+00:00
-- url     : https://prove2.me/theorems/79497f81-7c0e-5343-b82f-17e66bcac2ce
-- title:
--   Adelic U: inf Mat inf Proj
-- statement:
--   The Adelic U construction uses the inf Mat inf Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/OfInfProjInfMulOfFinProjFin.lean#L679-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/OfInfProjInfMulOfFinProjFin.lean#L679-L681

import Mathlib
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_2a.hex_33.Thm_GlobalTheory_AutFunCompare_continuous_extH
import Theorems.hex_c4.hex_4f.Thm_GlobalTheory_AutFunCompare_continuous_mapH
import Theorems.hex_bf.hex_6f.Thm_GlobalTheory_AutFunCompare_mapH_extH_self
import Theorems.hex_0b.hex_0f.Thm_GlobalTheory_AutFunCompare_mapH_extH_zero
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ} {w : InfinitePlace F}

theorem GlobalTheory.AdelicU.infMat_infProj (h : IsCMExt F E σ) (τ : EmbOver E w) (g : GAd σ J) :
    Formalism.MainNotions.StandardLattice.infMat σ J (infProj τ) g = (archEquiv J h τ (projArch σ J w g)).1.1 := by sorry
