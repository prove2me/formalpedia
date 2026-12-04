-- Prove2me | Theorems.hex_cc.hex_d9.Thm_GlobalTheory_DetNorm_local_quad
-- name    : GlobalTheory.DetNorm.local_quad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:09.980686+00:00
-- url     : https://prove2.me/theorems/ccd985b5-b686-54a2-988d-8724bfdfd4f3
-- title:
--   Det Norm: local quad
-- statement:
--   The Det Norm construction uses the local quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L22-L36

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.Examples₂
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.DetNorm.local_quad (v : HeightOneSpectrum (𝓞 H.F)) (N : ℤ) (hD : (((1 : ℤ) ^ 2 - 4 * N : ℤ) : 𝓞 H.F) ∉ v.asIdeal)
    (u : v.adicCompletionIntegers H.F) (hu : IsUnit u) :
    ∃ s t : v.adicCompletionIntegers H.F, (s : v.adicCompletion H.F) ^ 2 + (s : v.adicCompletion H.F) * t +
      (N : v.adicCompletion H.F) * (t : v.adicCompletion H.F) ^ 2 = u := by sorry
