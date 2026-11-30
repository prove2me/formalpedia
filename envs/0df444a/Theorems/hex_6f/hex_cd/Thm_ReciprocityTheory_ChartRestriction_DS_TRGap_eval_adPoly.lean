-- Prove2me | Theorems.hex_6f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_adPoly
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.eval_adPoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:00:18.535975+00:00
-- url     : https://prove2.me/theorems/6fcda091-5cf1-565a-aad6-40f82ebab3c2
-- title:
--   TRGap: eval ad Poly
-- statement:
--   The TRGap construction uses the eval ad Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysDiagSingle.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysDiagSingle.lean#L60-L64

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.eval_adPoly (k : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n × Fin n) :
    MvPolynomial.eval (Sum.elim (fun p => k p.1 p.2) (fun p => star (k p.1 p.2))) (adPoly ε x y) =
      adMat ε k x y := by sorry
