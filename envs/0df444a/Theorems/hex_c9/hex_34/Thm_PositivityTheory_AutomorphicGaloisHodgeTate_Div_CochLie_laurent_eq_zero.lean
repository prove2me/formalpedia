-- Prove2me | Theorems.hex_c9.hex_34.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_laurent_eq_zero
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.laurent_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:39.73069+00:00
-- url     : https://prove2.me/theorems/c9340572-fc99-5319-af2e-62515ba45855
-- title:
--   Coch Lie: laurent eq zero
-- statement:
--   The Coch Lie construction uses the laurent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L74-L86

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.Div PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie

theorem PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.laurent_eq_zero {K : Type} [Field K] [Infinite K] (L : LaurentPolynomial K)
    (h : ∀ u : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) u L = 0) : L = 0 := by sorry
