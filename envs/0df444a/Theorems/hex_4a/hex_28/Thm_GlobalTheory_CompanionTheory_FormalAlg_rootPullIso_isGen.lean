-- Prove2me | Theorems.hex_4a.hex_28.Thm_GlobalTheory_CompanionTheory_FormalAlg_rootPullIso_isGen
-- name    : GlobalTheory.CompanionTheory.FormalAlg.rootPullIso_isGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:19.04354+00:00
-- url     : https://prove2.me/theorems/4a2839d1-cd29-4bf1-8e09-c54a7f795638
-- title:
--   Formal Alg: root Pull Iso is Gen
-- statement:
--   The Formal Alg construction uses the root Pull Iso is Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L295-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L295-L333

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

theorem GlobalTheory.CompanionTheory.FormalAlg.rootPullIso_isGen (h : VeroneseRel u) (hQ : Q.IsLB) (hL : L.IsLB)
    (hm : ∀ w, SecMaps θ (secPull (u w) b) (secMono hD a w)) :
    (rootPullIso hk b hD a θ h hQ hL hm).IsGen := by sorry
