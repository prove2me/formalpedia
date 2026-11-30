-- Prove2me | Theorems.hex_6a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Giv_blockEval_first
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.blockEval_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:43:00.116045+00:00
-- url     : https://prove2.me/theorems/6a211784-afea-4231-990f-975ccac4d37b
-- title:
--   Giv: block Eval first
-- statement:
--   The Giv construction uses the block Eval first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L23-L25

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {T : Type} [Fintype T]

theorem GlobalTheory.CompanionTheory.Ar.Giv.blockEval_first {R : Type} [CommRing R] (P Q : T → R) (t : T) :
    blockEval P Q (graphFirst t) = P t := by sorry
