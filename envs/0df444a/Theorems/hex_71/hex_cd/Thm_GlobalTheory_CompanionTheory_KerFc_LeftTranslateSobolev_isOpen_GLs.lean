-- Prove2me | Theorems.hex_71.hex_cd.Thm_GlobalTheory_CompanionTheory_KerFc_LeftTranslateSobolev_isOpen_GLs
-- name    : GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.isOpen_GLs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:23:26.172441+00:00
-- url     : https://prove2.me/theorems/71cdf129-e13e-5515-bc96-d125e3ed49f2
-- title:
--   Left Translate Sobolev: is Open GLs
-- statement:
--   The Left Translate Sobolev construction uses the is Open GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L19-L21

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_8d.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.isOpen_GLs (n : ℕ) : IsOpen (GLs n) := by sorry
