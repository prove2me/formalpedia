-- Prove2me | Theorems.hex_5c.hex_9d.Thm_PositivityTheory_HtPt_Gf_minor_mul_upper
-- name    : PositivityTheory.HtPt.Gf.minor_mul_upper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:47:29.336404+00:00
-- url     : https://prove2.me/theorems/5c9d29f3-c23c-4678-bafd-ce7ef4f363bd
-- title:
--   Gf: minor mul upper
-- statement:
--   The Gf construction uses the minor mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsMinorNeZero.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsMinorNeZero.lean#L8-L36

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7b.hex_f1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsMinorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf

theorem PositivityTheory.HtPt.Gf.minor_mul_upper {B : Type} [CommRing B] {N i : ℕ} (hi : i ≤ N) (g U : Matrix (Fin N) (Fin N) B)
    (J : Fin i → Fin N) (hU : ∀ a b, b < a → U a b = 0) :
    ((g * U).submatrix J (Fin.castLE hi)).det =
      (g.submatrix J (Fin.castLE hi)).det * ∏ l : Fin i, U (Fin.castLE hi l) (Fin.castLE hi l) := by sorry
