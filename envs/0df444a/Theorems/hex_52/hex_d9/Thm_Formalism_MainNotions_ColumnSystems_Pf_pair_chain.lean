-- Prove2me | Theorems.hex_52.hex_d9.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_chain
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pair_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:06.705638+00:00
-- url     : https://prove2.me/theorems/52d987be-9333-5436-a859-03b3ab9dee1f
-- title:
--   Pf: pair chain
-- statement:
--   The Pf construction uses the pair chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L167-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L167-L247

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.pair_chain (p : ℕ) {s r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ)
    (rz ry : Fin s → Fin (r + 1) → ℕ) (A : ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) (jp : ℕ)
    (hP : IsPair A (fun i => coarseA p S (digitBlock rz ry) i) (fun i => coarseC p S aTop (digitBlock rz ry) i) mu lam) :
    IsChain ((blockData p S aTop aPlus m
        (pairBlock S rz ry (fun i => coarseA p S (digitBlock rz ry) i) mu lam jp)).lettersAt
        (pairLevel S (fun i => coarseA p S (digitBlock rz ry) i) mu) jp) (pairChain mu lam) := by sorry
