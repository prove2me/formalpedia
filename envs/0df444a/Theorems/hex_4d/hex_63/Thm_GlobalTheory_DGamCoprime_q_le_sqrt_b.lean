-- Prove2me | Theorems.hex_4d.hex_63.Thm_GlobalTheory_DGamCoprime_q_le_sqrt_b
-- name    : GlobalTheory.DGamCoprime.q_le_sqrt_b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:25.167204+00:00
-- url     : https://prove2.me/theorems/4d636b76-244e-5032-8cb9-3d3a4d8aedf3
-- title:
--   DGam Coprime: q le sqrt b
-- statement:
--   The DGam Coprime construction uses the q le sqrt b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DGamCoprime.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DGamCoprime.lean#L49-L64

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.DGamCoprime
variable {D : D7} (L : SizeData₂ D)

theorem GlobalTheory.DGamCoprime.q_le_sqrt_b (h : SizeCond L) (hd : 0 < D.host.d) (hq : 0 < D.host.q) :
    (D.host.q : ℝ) ≤ Real.sqrt L.sc.b := by sorry
