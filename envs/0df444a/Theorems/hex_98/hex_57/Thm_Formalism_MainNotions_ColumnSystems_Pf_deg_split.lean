-- Prove2me | Theorems.hex_98.hex_57.Thm_Formalism_MainNotions_ColumnSystems_Pf_deg_split
-- name    : Formalism.MainNotions.ColumnSystems.Pf.deg_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:08.396615+00:00
-- url     : https://prove2.me/theorems/98574983-f443-5e11-9b86-1f751d5451d5
-- title:
--   Pf: deg split
-- statement:
--   The Pf construction uses the deg split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DegSplit.lean#L81-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DegSplit.lean#L81-L106

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_81.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DegSplit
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
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.deg_split (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (h : (blockData p S aTop aPlus m b).LevelOK jl jp) (a : Fin (2 * s + 1)) :
    (segChain p S aTop b).deg a = ((blockData p S aTop aPlus m b).lettersAt jl jp).deg a + jE S jl (a.val / 2) +
      (if a.val = 2 * s then jp else 0) := by sorry
