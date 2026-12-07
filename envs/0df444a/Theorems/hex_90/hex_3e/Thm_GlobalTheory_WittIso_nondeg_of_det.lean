-- Prove2me | Theorems.hex_90.hex_3e.Thm_GlobalTheory_WittIso_nondeg_of_det
-- name    : GlobalTheory.WittIso.nondeg_of_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:18.855961+00:00
-- url     : https://prove2.me/theorems/903eed6e-9ff2-5b40-a06d-f4c476a86591
-- title:
--   Witt Iso: nondeg of det
-- statement:
--   The Witt Iso construction uses the nondeg of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorTranslation.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorTranslation.lean#L115-L123

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.WittIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.WittIso.nondeg_of_det (hJ : J.det ≠ 0) {v : Fin n → E} (hv : v ≠ 0) : ∃ p, form σ J p v ≠ 0 := by sorry
