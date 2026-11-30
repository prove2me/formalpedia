-- Prove2me | Theorems.hex_c6.hex_ef.Thm_PositivityTheory_Rg_Rsw_L_LPosExt_reC_inj
-- name    : PositivityTheory.Rg.Rsw.L.LPosExt.reC_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:57.323173+00:00
-- url     : https://prove2.me/theorems/c6ef400b-b810-4bfa-827e-80e3fd798238
-- title:
--   LPos Ext: re C inj
-- statement:
--   The LPos Ext construction uses the re C inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtC.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtC.lean#L28-L35

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_3e.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X]

theorem PositivityTheory.Rg.Rsw.L.LPosExt.reC_inj (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, Continuous f ∧ HasCompactSupport f) :
    Function.Injective (reC A hA) := by sorry
