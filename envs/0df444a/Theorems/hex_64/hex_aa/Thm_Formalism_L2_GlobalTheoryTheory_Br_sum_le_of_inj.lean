-- Prove2me | Theorems.hex_64.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Br_sum_le_of_inj
-- name    : Formalism.L2.GlobalTheoryTheory.Br.sum_le_of_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:32:39.677658+00:00
-- url     : https://prove2.me/theorems/64aa83b0-244e-5472-9ead-d33bcbaac447
-- title:
--   Br: sum le of inj
-- statement:
--   The Br construction uses the sum le of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClassesFrames.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClassesFrames.lean#L61-L68

import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8b.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClassesFrames
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField

theorem Formalism.L2.GlobalTheoryTheory.Br.sum_le_of_inj {α β : Type} [Fintype α] [Fintype β] (f : α → β) (hf : Function.Injective f) (a : α → ℝ) (b : β → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, 0 ≤ b y) (hab : ∀ x, a x ≤ B * b (f x)) : ∑ x, a x ≤ B * ∑ y, b y := by sorry
