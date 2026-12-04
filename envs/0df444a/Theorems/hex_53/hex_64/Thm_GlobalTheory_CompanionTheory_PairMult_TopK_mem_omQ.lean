-- Prove2me | Theorems.hex_53.hex_64.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_mem_omQ
-- name    : GlobalTheory.CompanionTheory.PairMult.TopK.mem_omQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:19.213477+00:00
-- url     : https://prove2.me/theorems/53645d12-3fe3-5702-9321-7d91a669cab2
-- title:
--   Top K: mem om Q
-- statement:
--   The Top K construction uses the mem om Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L43-L44

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.TopK.mem_omQ {lev : Fin n → ℕ} {l : Lt n} : l ∈ omQ lev ↔ l.1 = true ∧ lev l.2.1.1 < lev l.2.1.2 := by sorry
