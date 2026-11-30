-- Prove2me | Theorems.hex_cf.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_one__0af6245a9fc3
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_one__0af6245a9fc3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:12.188672+00:00
-- url     : https://prove2.me/theorems/cfd2067f-dca4-5882-94bb-579a2d267223
-- title:
--   P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac one  0af6245a9fc3: P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac one  0af6245a9fc3
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac one  0af6245a9fc3 construction uses the P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac one  0af6245a9fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L26-L27

import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMinorSumFrameIdentityStatement
import Definitions.hex_5f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.StepExpr
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_one__0af6245a9fc3 (j : ℕ) (i : Fin N) : detFac j i (1 : Matrix (Fin N) (Fin N) R) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«CovGraph».«StepExpr».«detFac_one'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_one__0af6245a9fc3
