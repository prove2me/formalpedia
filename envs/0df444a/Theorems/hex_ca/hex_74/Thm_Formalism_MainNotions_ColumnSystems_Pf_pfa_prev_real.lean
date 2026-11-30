-- Prove2me | Theorems.hex_ca.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_prev_real
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pfa_prev_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:52.114492+00:00
-- url     : https://prove2.me/theorems/ca742ec7-d2a1-5a95-bf5a-997a3470fc63
-- title:
--   Pf: pfa prev real
-- statement:
--   The Pf construction uses the pfa prev real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L189-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L189-L202

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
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
open Formalism.MainNotions.G
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.pfa_prev_real [NeZero r] (hP : IsPair A Ai Ci mu lam) (i : Fin s) :
    ((mu ⟨2 * i.val + 1, by omega⟩ (0 : Fin r).succ : ℤ) : ℝ) ≤
      ∑ l : Fin s, if l.val < i.val then (Ai l : ℝ) else 0 := by sorry
