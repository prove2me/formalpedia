-- Prove2me | Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
-- name    : Formalism.MainNotions.ColumnSystems.Pf.levE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:16:35.313646+00:00
-- url     : https://prove2.me/theorems/b1af943e-1b02-5e29-996a-ab552b18cb62
-- title:
--   Pf: lev E
-- statement:
--   The Pf construction uses the lev E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L166-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L166-L177

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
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
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.levE (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (i : Fin s) :
    ((blockData p S aTop aPlus m b).lettersAt jl jp).deg ⟨2 * i.val + 1, by omega⟩ =
      (if i.val < S.sigma then coarseC p S aTop b i - b.sg i else coarseC p S aTop b i) - jE S jl i.val := by sorry
