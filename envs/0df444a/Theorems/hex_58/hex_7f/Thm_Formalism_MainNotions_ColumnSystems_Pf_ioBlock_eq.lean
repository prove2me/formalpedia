-- Prove2me | Theorems.hex_58.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioBlock_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T05:45:07.902139+00:00
-- url     : https://prove2.me/theorems/587fd66a-04a4-5cd7-8261-f71080782fa7
-- title:
--   Pf: io Block eq
-- statement:
--   The Pf construction uses the io Block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCoreDef.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCoreDef.lean#L15-L18

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.ioBlock_eq (K : Type) [CommRing K] (p : ℕ) (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (u : MvPolynomial (BVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t) K) :
    ioBlock K p C0 CE1 CE2 X j b u =
      digitMon K C0 CE1 CE2 X j b * sTopMon K p C0 CE1 CE2 X j b * ioA K p C0 CE1 CE2 X j u := by sorry
