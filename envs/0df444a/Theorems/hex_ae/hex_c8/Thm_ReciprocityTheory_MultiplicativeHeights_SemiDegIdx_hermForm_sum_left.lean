-- Prove2me | Theorems.hex_ae.hex_c8.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_hermForm_sum_left
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.hermForm_sum_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:01:40.909729+00:00
-- url     : https://prove2.me/theorems/aec8c966-f4cb-4063-9a36-543c66f2f2ea
-- title:
--   Semi Deg Idx: herm Form sum left
-- statement:
--   The Semi Deg Idx construction uses the herm Form sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L17-L23

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_42.hex_09.Def_ReciprocityTheory_SemistableReduction_SemiDegCB
import Definitions.hex_5e.hex_7d.Def_Lemmata_MiscLemmasR_Imports
import Definitions.hex_e7.hex_a9.Def_ReciprocityTheory_SemistableReduction_SemiDegCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiDegIdx
open NumberField Matrix
open scoped nonZeroDivisors

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.hermForm_sum_left {K : Type} [Field K] [NumberField K] {r : ℕ} (S : HermForm K r)
    {ι : Type} (s : Finset ι) (u : ι → Fin r → K) (w : Fin r → K) :
    S.h (∑ i ∈ s, u i) w = ∑ i ∈ s, S.h (u i) w := by sorry
