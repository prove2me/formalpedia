-- Prove2me | Theorems.hex_80.hex_cf.Thm_LateralTheory_EtaleTrace_JetSpanPf_fst_mem
-- name    : LateralTheory.EtaleTrace.JetSpanPf.fst_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:43.532977+00:00
-- url     : https://prove2.me/theorems/80cfafff-3a23-52e8-9e23-0b7966d401fc
-- title:
--   Jet Span Pf: fst mem
-- statement:
--   The Jet Span Pf construction uses the fst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L32-L36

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

theorem LateralTheory.EtaleTrace.JetSpanPf.fst_mem {n : ℕ} (v : Fin n → K) (i : Fin n) (hi : v i = 1) (x : K) :
    ((x, 0) : K × Ω[K⁄k]) ∈ Submodule.span K (Set.range (LateralTheory.EtaleTrace.Cov.jet k v)) := by sorry
