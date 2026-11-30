-- Prove2me | Theorems.hex_91.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tform_wK
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tform_wK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:43:20.065105+00:00
-- url     : https://prove2.me/theorems/91cd97ff-052f-534e-8642-26dc668fe201
-- title:
--   TRGap: tform w K
-- statement:
--   The TRGap construction uses the tform w K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L29-L49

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tform_wK (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Kset ε) (y y' : TensorProduct ℂ D (Fock n)) :
    tform (wK hD hk y) (wK hD hk y') = tform y y' := by sorry
