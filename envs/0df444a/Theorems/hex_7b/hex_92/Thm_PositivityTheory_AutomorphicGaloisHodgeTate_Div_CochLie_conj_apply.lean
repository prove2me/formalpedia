-- Prove2me | Theorems.hex_7b.hex_92.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_conj_apply
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.conj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:26.915639+00:00
-- url     : https://prove2.me/theorems/7b928252-7b08-5b2c-9c74-a6fe1ae7f048
-- title:
--   Coch Lie: conj apply
-- statement:
--   The Coch Lie construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L88-L91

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

theorem PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.conj_apply {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (d : ι → R)
    (B : Matrix ι ι R) (a b : ι) : (A * Matrix.diagonal d * B) a b = ∑ j, A a j * d j * B j b := by sorry
