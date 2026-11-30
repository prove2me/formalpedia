-- Prove2me | Theorems.hex_ad.hex_52.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_sum_pairs
-- name    : GlobalTheory.CompanionTheory.Hodge.Prism.sum_pairs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:16:14.74783+00:00
-- url     : https://prove2.me/theorems/ad52f134-4067-5643-9bc8-137abb70b07a
-- title:
--   Prism: sum pairs
-- statement:
--   The Prism construction uses the sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L14-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L14-L67

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism

theorem GlobalTheory.CompanionTheory.Hodge.Prism.sum_pairs {M : Type} [AddCommGroup M] (n : ℕ) (T : Fin (n + 3) → Fin (n + 2) → M)
    (S : Fin (n + 2) → Fin (n + 1) → M)
    (h1 : ∀ i j, i ≤ j.castSucc → T i.castSucc j.succ = - S i j)
    (h2 : ∀ i j, j.castSucc < i → T i.succ j.castSucc = - S i j) :
    ∑ i, ∑ j, S i j + ∑ j, ∑ i, T i j = ∑ j : Fin (n + 2), (T j.castSucc j + T j.succ j) := by sorry
