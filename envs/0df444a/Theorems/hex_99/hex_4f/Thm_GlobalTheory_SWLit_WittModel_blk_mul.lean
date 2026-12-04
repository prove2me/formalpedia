-- Prove2me | Theorems.hex_99.hex_4f.Thm_GlobalTheory_SWLit_WittModel_blk_mul
-- name    : GlobalTheory.SWLit.WittModel.blk_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:29:32.421483+00:00
-- url     : https://prove2.me/theorems/994fb475-ac2b-5135-abf8-70be9ff40a8a
-- title:
--   Witt Model: blk mul
-- statement:
--   The Witt Model construction uses the blk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L15-L17

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWLit
open GlobalTheory GlobalTheory.SWLit GlobalTheory.SWLit.WittModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.SWLit.WittModel.blk_mul {R : Type} [CommRing R] (a b c d a' b' c' d' : Matrix (Fin n) (Fin n) R) :
    blk a b c d * blk a' b' c' d' = blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by sorry
