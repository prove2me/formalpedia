-- Prove2me | Theorems.hex_b3.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_level_bounds
-- name    : Formalism.MainNotions.ColumnSystems.Pf.level_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:18.832002+00:00
-- url     : https://prove2.me/theorems/b3b238b3-d5ab-5956-8e5a-366f7b046866
-- title:
--   Pf: level bounds
-- statement:
--   The Pf construction uses the level bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L99-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L99-L129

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

theorem Formalism.MainNotions.ColumnSystems.Pf.level_bounds (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (h : (blockData p S aTop aPlus m b).LevelOK jl jp) :
    (∀ i : Fin s, S.sigma ≤ i.val → jE S jl i.val ≤ b.o i ∧ jE S jl i.val ≤ coarseC p S aTop b i) ∧ jp ≤ b.oPlus := by sorry
