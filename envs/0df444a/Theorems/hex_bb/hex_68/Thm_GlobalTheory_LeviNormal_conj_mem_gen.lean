-- Prove2me | Theorems.hex_bb.hex_68.Thm_GlobalTheory_LeviNormal_conj_mem_gen
-- name    : GlobalTheory.LeviNormal.conj_mem_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:12.219803+00:00
-- url     : https://prove2.me/theorems/bb68f121-4c50-5a38-b765-8fb0ae4e48bb
-- title:
--   Levi Normal: conj mem gen
-- statement:
--   The Levi Normal construction uses the conj mem gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalisesUnip.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalisesUnip.lean#L20-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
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
open GlobalTheory GlobalTheory.LeviNormal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LeviNormal.conj_mem_gen {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} (H : Plane E n n₁) (g : UA σ J) (c d : AE F E)
    (hcd : c * d = 1) (hx : mat g *ᵥ incV F H.x = c • incV F H.x) (hx' : mat g⁻¹ *ᵥ incV F H.x = d • incV F H.x)
    (hι' : mat g⁻¹ * incM F H.ι = incM F H.ι) (u : UA σ J)
    (hu : mat u *ᵥ incV F H.x = incV F H.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x) :
    mat (g * u * g⁻¹) *ᵥ incV F H.x = incV F H.x ∧
      ∀ z, ∃ a : AE F E, mat (g * u * g⁻¹) *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x := by sorry
