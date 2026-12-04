-- Prove2me | Theorems.hex_59.hex_a5.Thm_Formalism_L2_Col_max_slope_orthogonal_neg_log
-- name    : Formalism.L2.Col.max_slope_orthogonal_neg_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:55:38.139435+00:00
-- url     : https://prove2.me/theorems/59a5783a-596e-56ce-912e-b4a8df1ca68e
-- title:
--   Col: max slope orthogonal neg log
-- statement:
--   The Col construction uses the max slope orthogonal neg log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MaxSlopeOrthogonalNegLog.lean#L95-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MaxSlopeOrthogonalNegLog.lean#L95-L118

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]

theorem Formalism.L2.Col.max_slope_orthogonal_neg_log (A : HLat K) (hA : FrameOK A) {γ : Type} [Fintype γ] [Nonempty γ] (e : γ → A.V) (he : ∀ c, e c ≠ 0)
    (horth : ∀ c c', c ≠ c' → ∀ v, majAt A.b A.X v (e c) (e c') = 0) (c0 : ℝ) (hc0 : 0 < c0)
    (hn : ∀ c v, c0 ≤ normAt A.b A.X v (e c) ^ 2) :
    muMaxDef A.b A.X (⨆ c, Submodule.span (𝓞 K) ({e c} : Set A.V)) ≤ -Real.log c0 := by sorry
