-- Prove2me | Theorems.hex_75.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_coord_ff_basis
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.coord_ff_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:28.22588+00:00
-- url     : https://prove2.me/theorems/75e589da-bebf-5f93-ab34-04c7f428b236
-- title:
--   TRGap: coord ff basis
-- statement:
--   The TRGap construction uses the coord ff basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L25-L27

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.coord_ff_basis (k : Matrix (Fin n) (Fin n) ℂ) (s s' : Finset (Fin (n * n))) :
    (fockBasis n).coord s (ff ε k (fockBasis n s')) = ffMat ε k s s' := by sorry
