-- Prove2me | Theorems.hex_55.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_fiber
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sum_fiber
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:12:19.230047+00:00
-- url     : https://prove2.me/theorems/55d0bae3-3c78-5cc0-ae83-80328c502c91
-- title:
--   Pf: sum fiber
-- statement:
--   The Pf construction uses the sum fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L295-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L295-L305

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.sum_fiber (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (μ : BV C0 CE1 CE2 X j →₀ ℕ) (hμ : HomExp C0 CE1 CE2 X j b μ) (x : X.TT × Bool) :
    open Classical in
    ∑ v ∈ Finset.univ.filter (fun v => (symVar C0 CE1 CE2 X j v).1 = x), μ v = cdeg C0 CE1 CE2 X j b x := by sorry
