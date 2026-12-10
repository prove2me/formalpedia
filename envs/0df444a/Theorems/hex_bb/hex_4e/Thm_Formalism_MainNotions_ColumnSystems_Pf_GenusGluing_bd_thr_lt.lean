-- Prove2me | Theorems.hex_bb.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_bd_thr_lt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.bd_thr_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T04:50:33.144848+00:00
-- url     : https://prove2.me/theorems/bb4ea618-89a7-5543-8509-99f58382f06a
-- title:
--   Genus Gluing: bd thr lt
-- statement:
--   The Genus Gluing construction uses the bd thr lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L144-L151

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.bd_thr_lt {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (q : ℕ) (h : q < S.t) :
    (blockData p S aTop aPlus m b).T.thr (⟨q, Nat.lt_succ_of_lt h⟩ : Fin (S.t + 1)) =
      ((⌊((cap p S b (S.sigma + q) : ℤ) : ℝ) - m⌋ : ℤ) : WithTop ℤ) := by sorry
