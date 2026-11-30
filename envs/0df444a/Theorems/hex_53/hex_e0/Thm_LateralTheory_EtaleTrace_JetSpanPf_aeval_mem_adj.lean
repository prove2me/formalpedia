-- Prove2me | Theorems.hex_53.hex_e0.Thm_LateralTheory_EtaleTrace_JetSpanPf_aeval_mem_adj
-- name    : LateralTheory.EtaleTrace.JetSpanPf.aeval_mem_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:31:10.806963+00:00
-- url     : https://prove2.me/theorems/53e0ea25-b95d-5121-9246-3a6d32ca4253
-- title:
--   Jet Span Pf: aeval mem adj
-- statement:
--   The Jet Span Pf construction uses the aeval mem adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L10-L12

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.JetSpanPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.EtaleTrace.JetSpanPf.aeval_mem_adj {n : ℕ} (v : Fin n → K) (g : MvPolynomial (Fin n) k) :
    aeval v g ∈ Algebra.adjoin k (Set.range v) := by sorry
