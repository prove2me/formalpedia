-- Prove2me | Theorems.hex_ba.hex_0e.Thm_LateralTheory_Q_SLayerCut_sha_le
-- name    : LateralTheory.Q.SLayerCut.sha_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:26.635261+00:00
-- url     : https://prove2.me/theorems/ba0e4132-189e-58a5-9de2-ed1fa93ee4c1
-- title:
--   SLayer Cut: sha le
-- statement:
--   The SLayer Cut construction uses the sha le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SLayerCut.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SLayerCut.lean#L40-L53

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Rootdeg
import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Polynomial UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Tower
open LateralTheory LateralTheory.Q LateralTheory.Q.SLayerCut

theorem LateralTheory.Q.SLayerCut.sha_le (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (l E m : ℕ)
    [Fact l.Prime] (hμ : HasMuQ l L) (hE : 1 ≤ E) (h : IsLayer l m L L') : shaInv L l E ≤ shaInv L' l E := by sorry
