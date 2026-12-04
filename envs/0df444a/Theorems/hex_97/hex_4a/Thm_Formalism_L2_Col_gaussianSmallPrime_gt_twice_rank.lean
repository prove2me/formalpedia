-- Prove2me | Theorems.hex_97.hex_4a.Thm_Formalism_L2_Col_gaussianSmallPrime_gt_twice_rank
-- name    : Formalism.L2.Col.gaussianSmallPrime_gt_twice_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:58:02.374989+00:00
-- url     : https://prove2.me/theorems/974a3b57-cf74-5859-b72d-43ba028fbaae
-- title:
--   Col: gaussian Small Prime gt twice rank
-- statement:
--   The Col construction uses the gaussian Small Prime gt twice rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsInst.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsInst.lean#L65-L68

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)

theorem Formalism.L2.Col.gaussianSmallPrime_gt_twice_rank : 2 * (gaussFields ι LL hE).f * Examples₂.R0.k < (gaussianPrimesSmall ι LL hE).g 0 - 1 := by sorry
