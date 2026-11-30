-- Prove2me | Theorems.hex_d9.hex_b6.Thm_Formalism_IndefR_LowestKTypeSmoothness_smoothOnH_of_isSmoothVecU
-- name    : Formalism.IndefR.LowestKTypeSmoothness.smoothOnH_of_isSmoothVecU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:35.747175+00:00
-- url     : https://prove2.me/theorems/d9b62e5c-7168-5b9d-b0b0-9b12ca23a4f0
-- title:
--   Lowest KType Smoothness: smooth On H of is Smooth Vec U
-- statement:
--   The Lowest KType Smoothness construction uses the smooth On H of is Smooth Vec U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LowestKType.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LowestKType.lean#L13-L17

import Definitions.hex_30.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_PublishedAut
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.LowestKTypeSmoothness
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.LowestKTypeSmoothness.smoothOnH_of_isSmoothVecU {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H)
    (h : ReciprocityTheory.ChartRestriction.DS.IsSmoothVecU ε σ w) :
    PI.UpqRep.SmoothOnH (PI.UpqRep.Jm ε) (fun g => σ g w) := by sorry
