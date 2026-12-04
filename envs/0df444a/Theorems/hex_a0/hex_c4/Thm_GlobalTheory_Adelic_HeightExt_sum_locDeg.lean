-- Prove2me | Theorems.hex_a0.hex_c4.Thm_GlobalTheory_Adelic_HeightExt_sum_locDeg
-- name    : GlobalTheory.Adelic.HeightExt.sum_locDeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:12.046054+00:00
-- url     : https://prove2.me/theorems/a0c42a3f-f67d-588b-ae3c-df6745e82d13
-- title:
--   Height Ext: sum loc Deg
-- statement:
--   The Height Ext construction uses the sum loc Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeAlgebraMap.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeAlgebraMap.lean#L46-L60

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightExt
open NumberField IsDedekindDomain GlobalTheory.ChowHt GlobalTheory.Adelic
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.Adelic.HeightExt.sum_locDeg (v : HeightOneSpectrum (𝓞 K)) :
    ∑ w ∈ (finite_fiber (L := L) v).toFinset, locDeg K w = Module.finrank K L := by sorry
