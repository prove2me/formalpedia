-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GlobalTheory_DGamCoprime_primes_gt
-- name    : GlobalTheory.DGamCoprime.primes_gt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:41.929868+00:00
-- url     : https://prove2.me/theorems/4d5bac93-442e-5938-ad4d-7190a617960c
-- title:
--   DGam Coprime: primes gt
-- statement:
--   The DGam Coprime construction uses the primes gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DGamCoprime.lean#L66-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DGamCoprime.lean#L66-L95

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem GlobalTheory.DGamCoprime.primes_gt (hS : SizesAt L) (hT : L.TuGe) :
    (∀ u, 2 * D.R.f * D.R.N D.R.m + 1 < (D.mem u).A.T) ∧
    (∀ a, 2 * D.R.f * D.R.N D.R.m + 1 < D.host.g a) ∧
    2 * D.R.f * D.R.N D.R.m + 1 < D.host.q ∧ 2 * D.R.f * D.R.N D.R.m + 1 < D.host.d := by sorry
