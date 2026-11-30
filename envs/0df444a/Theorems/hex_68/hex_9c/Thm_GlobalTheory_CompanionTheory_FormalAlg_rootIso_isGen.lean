-- Prove2me | Theorems.hex_68.hex_9c.Thm_GlobalTheory_CompanionTheory_FormalAlg_rootIso_isGen
-- name    : GlobalTheory.CompanionTheory.FormalAlg.rootIso_isGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:40.639342+00:00
-- url     : https://prove2.me/theorems/689cfc98-82f8-480b-955b-d32e0a1e9c25
-- title:
--   Formal Alg: root Iso is Gen
-- statement:
--   The Formal Alg construction uses the root Iso is Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L194-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean#L194-L221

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

theorem GlobalTheory.CompanionTheory.FormalAlg.rootIso_isGen (h : VeroneseRel u) : (rootIso hk h).IsGen := by sorry
