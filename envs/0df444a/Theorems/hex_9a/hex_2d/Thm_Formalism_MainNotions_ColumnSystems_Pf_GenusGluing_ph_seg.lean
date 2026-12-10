-- Prove2me | Theorems.hex_9a.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_ph_seg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.ph_seg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T04:50:37.54871+00:00
-- url     : https://prove2.me/theorems/9a2dcbf4-85fe-592b-a7fa-6f66dc9ea235
-- title:
--   Genus Gluing: ph seg
-- statement:
--   The Genus Gluing construction uses the ph seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L153-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L153-L257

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.ph_seg {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
    (j : Fin (numSeg X.TT)) (y : Tx X.m (L.LL j))
    (hy : y ∈ sAll (L.LL j) (BDk C0 CE1 CE2 mu X β j).T.J (BDk C0 CE1 CE2 mu X β j).T.thr)
    (hB : BLk C0 Cde CE1 CE2 X E j (β j))
    (hnum1 : (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then ((β j).sg l : ℤ) else 0)) ≤
      ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - mu⌋)
    (hnum2 : ∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      (∑ l : Fin (segS X.TT j), (if (l : ℕ) ≤ (i : ℕ) then ((β j).w l : ℤ) else 0)) +
        (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then ((β j).sg l : ℤ) else 0)) ≤
        ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - mu⌋)
    (hm : 2 * segS X.TT j + 1 < X.m) :
    Col.PH (L.LL j).vec (L.LL j).deg y.1.1.mu (nuS C0 CE1 CE2 mu X β j) := by sorry
