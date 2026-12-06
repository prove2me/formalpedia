-- Prove2me | Theorems.hex_bc.hex_ac.Thm_GlobalTheory_CMArg_exists_im_ne_zero
-- name    : GlobalTheory.CMArg.exists_im_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:29:10.062754+00:00
-- url     : https://prove2.me/theorems/bcac784f-03c9-5494-b8f4-7ea5f03786c1
-- title:
--   CMArg: exists im ne zero
-- statement:
--   The CMArg construction uses the exists im ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsElementAngleNontrivial.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsElementAngleNontrivial.lean#L12-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivial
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
open GlobalTheory GlobalTheory.CMArg

theorem GlobalTheory.CMArg.exists_im_ne_zero {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (τ : E →+* ℂ) :
    ∃ x : E, (τ x).im ≠ 0 := by sorry
