-- Prove2me | Theorems.hex_80.hex_0b.Thm_LateralTheory_EtaleTrace_JetSpanPf_essFT
-- name    : LateralTheory.EtaleTrace.JetSpanPf.essFT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:05.742332+00:00
-- url     : https://prove2.me/theorems/800bb1ea-9fc1-5951-9737-24c298746541
-- title:
--   Jet Span Pf: ess FT
-- statement:
--   The Jet Span Pf construction uses the ess FT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L14-L27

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

theorem LateralTheory.EtaleTrace.JetSpanPf.essFT {n : ℕ} (v : Fin n → K)
    (hz : ∀ z : K, ∃ f g : MvPolynomial (Fin n) k, z = aeval v g / aeval v f) :
    Algebra.EssFiniteType k K := by sorry
