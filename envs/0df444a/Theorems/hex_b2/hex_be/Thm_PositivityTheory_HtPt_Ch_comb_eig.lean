-- Prove2me | Theorems.hex_b2.hex_be.Thm_PositivityTheory_HtPt_Ch_comb_eig
-- name    : PositivityTheory.HtPt.Ch.comb_eig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:35:04.228436+00:00
-- url     : https://prove2.me/theorems/b2be3b2c-a64b-5351-98f9-bc1f2c1b9393
-- title:
--   Ch: comb eig
-- statement:
--   The Ch construction uses the comb eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChSplit.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChSplit.lean#L14-L19

import Mathlib
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch

theorem PositivityTheory.HtPt.Ch.comb_eig {K O V k : Type} [Field K] [Field k] [Algebra k K] [AddCommGroup V] [Module K V]
    (ρ : O → V →ₗ[K] V) (χ : O → k) {x : V} (hx : x ∈ eig ρ fun a => algebraMap k K (χ a))
    {m : ℕ} (c : Fin m → k) (a : Fin m → O) :
    ∑ j, algebraMap k K (c j) • ρ (a j) x = algebraMap k K (∑ j, c j * χ (a j)) • x := by sorry
