-- Prove2me | Theorems.hex_4f.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_costly_succ
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.PH.costly_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:08:23.076519+00:00
-- url     : https://prove2.me/theorems/4f3b3d71-3f2b-4fd1-a7cb-487bcb0eb9e6
-- title:
--   PH: costly succ
-- statement:
--   The PH construction uses the costly succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L183-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L183-L205

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.PH.costly_succ (h : PH vecc B ka nu) (i : Fin N) (c : ℤ) :
    IsCostly (muP nu ka) c i.succ ↔ colH (ka i.castSucc) c < colH (ka i.succ) c := by sorry
