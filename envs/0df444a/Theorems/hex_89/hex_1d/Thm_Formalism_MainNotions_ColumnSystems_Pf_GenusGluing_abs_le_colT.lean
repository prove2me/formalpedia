-- Prove2me | Theorems.hex_89.hex_1d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_abs_le_colT
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.abs_le_colT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T01:06:27.031785+00:00
-- url     : https://prove2.me/theorems/891de6db-a029-54f9-8843-44059a782db5
-- title:
--   Genus Gluing: abs le col T
-- statement:
--   The Genus Gluing construction uses the abs le col T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L15-L19

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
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
variable {N K : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.abs_le_colT (ka : Fin (N + 1) → Fin K → ℤ) (i : Fin (N + 1)) (a : Fin K) :
    |ka i a| ≤ ∑ i, ∑ m, |ka i m| := by sorry
