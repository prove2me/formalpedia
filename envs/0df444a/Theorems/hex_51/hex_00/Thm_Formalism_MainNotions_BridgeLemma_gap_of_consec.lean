-- Prove2me | Theorems.hex_51.hex_00.Thm_Formalism_MainNotions_BridgeLemma_gap_of_consec
-- name    : Formalism.MainNotions.BridgeLemma.gap_of_consec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:46.390791+00:00
-- url     : https://prove2.me/theorems/51001210-1670-5c57-8525-2c464cdfb604
-- title:
--   Bridge Lemma: gap of consec
-- statement:
--   The Bridge Lemma construction uses the gap of consec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L23-L33

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ}

theorem Formalism.MainNotions.BridgeLemma.gap_of_consec {N : ℕ} (lam : Fin N → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (h : ∀ (i : Fin N) (h : i.1 + 1 < N), G < lam i - lam ⟨i.1 + 1, h⟩) :
    ∀ (d : ℕ) (a : Fin N) (hd : a.1 + d + 1 < N), G < lam a - lam ⟨a.1 + d + 1, hd⟩ := by sorry
