-- Prove2me | Theorems.hex_95.hex_62.Thm_GlobalTheory_CompanionTheory_FormalAlg_appLE_rootRatio_chart
-- name    : GlobalTheory.CompanionTheory.FormalAlg.appLE_rootRatio_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:04.779992+00:00
-- url     : https://prove2.me/theorems/9562e8a1-ebe9-50a7-823c-bd3353b7b1a8
-- title:
--   Formal Alg: app LE root Ratio chart
-- statement:
--   The Formal Alg construction uses the app LE root Ratio chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L236-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L236-L243

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_d6.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
variable {X : Scheme.{0}} {Q : LB X} {k : ℕ} (hk : 1 ≤ k) {τ : Type} (u : (Fin k → τ) → LB.Sec Q)
variable {u}
variable (u)
variable {u}
variable {Y : Scheme.{0}} (b : Y ⟶ X) {L : LB Y} {d D : ℤ} (hD : d * k = D)
  (a : τ → LB.Sec (pw L d)) (θ : LB.Iso (Q.pull b) (pw L D))

theorem GlobalTheory.CompanionTheory.FormalAlg.appLE_rootRatio_chart {W : Y.Opens} {i : τ} (j : τ) {c : Q.ι} (hi : W ≤ b ⁻¹ᵁ rootChart u i)
    (hc : W ≤ b ⁻¹ᵁ Q.U c) :
    (b.appLE _ W hi).hom (rootRatio hk u i j) * (b.appLE _ W hc).hom ((u fun _ => i).f c) =
      (b.appLE _ W hc).hom ((u (oneLetter hk i j)).f c) := by sorry
