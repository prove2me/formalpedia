-- Prove2me | Theorems.hex_8b.hex_5f.Thm_GlobalTheory_ThK_EvAt0_Coef_form_swap
-- name    : GlobalTheory.ThK.EvAt0.Coef.form_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:12:27.030322+00:00
-- url     : https://prove2.me/theorems/8b5f943c-e178-5a47-8160-c11904be62f6
-- title:
--   Coef: form swap
-- statement:
--   The Coef construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneModelRestrictionCompatible.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneModelRestrictionCompatible.lean#L16-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
import Definitions.hex_b2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneModelRestrictionCompatible
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.Coef
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.EvAt0.Coef.form_swap {σ : E →ₐ[F] E} {d : ℕ} {J : Matrix (Fin d) (Fin d) E} (hs : ∀ i j, σ (J j i) = -J i j)
    (hσ : ∀ x, σ (σ x) = x) (a b : Fin d → E) : form σ J a b = -σ (form σ J b a) := by sorry
