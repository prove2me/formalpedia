-- Prove2me | Theorems.hex_d5.hex_3d.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_md_plS
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ColF.md_plS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:53:04.719021+00:00
-- url     : https://prove2.me/theorems/d53d2ebd-b300-5bbe-afc7-760d20b60568
-- title:
--   Col F: md pl S
-- statement:
--   The Col F construction uses the md pl S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/HomGMonomial.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/HomGMonomial.lean#L75-L84

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)

theorem Formalism.MainNotions.ColumnSystems.Pf.ColF.md_plS (c : ℤ) (l : X.TT × Bool) :
    multideg (plS C0 CE1 CE2 mu X β j c) l = ∑ t : Fin (2 * segS X.TT j + 1 + 1),
      if nuS C0 CE1 CE2 mu X β j t.val < c ∧ c ≤ nuS C0 CE1 CE2 mu X β j (t.val + 1) then
        (if lamS X j t = l then PS X j t else 0) else 0 := by sorry
