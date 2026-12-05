-- Prove2me | Theorems.hex_d9.hex_82.Thm_GlobalTheory_ZetaPartial_invSq_nonneg
-- name    : GlobalTheory.ZetaPartial.invSq_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:43.128898+00:00
-- url     : https://prove2.me/theorems/d9822fe3-bffc-5810-908d-046fb99404f8
-- title:
--   Zeta Partial: inv Sq nonneg
-- statement:
--   The Zeta Partial construction uses the inv Sq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLFactorProductBounded.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLFactorProductBounded.lean#L16-L16

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ZetaPartial.invSq_nonneg (w : HeightOneSpectrum (𝓞 E)) : 0 ≤ invSq w := by sorry
