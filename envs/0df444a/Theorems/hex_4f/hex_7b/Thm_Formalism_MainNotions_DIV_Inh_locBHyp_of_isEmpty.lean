-- Prove2me | Theorems.hex_4f.hex_7b.Thm_Formalism_MainNotions_DIV_Inh_locBHyp_of_isEmpty
-- name    : Formalism.MainNotions.DIV.Inh.locBHyp_of_isEmpty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:35.59391+00:00
-- url     : https://prove2.me/theorems/4f7b9b43-4a16-5169-9df4-1571c5bf9a15
-- title:
--   Inh: loc BHyp of is Empty
-- statement:
--   The Inh construction uses the loc BHyp of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L275-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L275-L283

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.locBHyp_of_isEmpty (D : D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) (hP : ∀ Z, IsEmpty (L.Pt Z))
    (O : L.Sh L.Xm) (hO : L.IsInv O) (hk : L.IsInv L.piPP → ∀ c, L.IsInv (L.keySh c)) : LocBHyp D L := by sorry
