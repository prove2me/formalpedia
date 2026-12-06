-- Prove2me | Theorems.hex_5a.hex_4e.Thm_GlobalTheory_QuadSigns_isReal_comp
-- name    : GlobalTheory.QuadSigns.isReal_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:47.59109+00:00
-- url     : https://prove2.me/theorems/5a4e3d14-b79c-520c-aafc-b635fd5138ae
-- title:
--   Quad Signs: is Real comp
-- statement:
--   The Quad Signs construction uses the is Real comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L31-L36

import Mathlib
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
import Definitions.hex_a9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementNegativeAtTwoEmbeddings
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QuadSigns
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.QuadSigns.isReal_comp (σ : L →+* L) (hK : ∀ x : K, σ (algebraMap K L x) = algebraMap K L x)
    (hc : ∀ (φ : L →+* ℂ) (x : L), φ (σ x) = (starRingEnd ℂ) (φ x)) (φ : L →+* ℂ) :
    ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) := by sorry
