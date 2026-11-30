-- Prove2me | Theorems.hex_65.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_inv_map__7231143a2694
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_inv_map__7231143a2694
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:17.293127+00:00
-- url     : https://prove2.me/theorems/65082526-abac-5a52-8097-6efc215e4cc0
-- title:
--   P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr inv map  7231143a2694: P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr inv map  7231143a2694
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr inv map  7231143a2694 construction uses the P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr inv map  7231143a2694 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L49-L53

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_inv_map__7231143a2694 {A B : Type} [Field A] [Field B] (f : A →+* B) {T : Matrix (Fin N) (Fin N) A} (hd : T.det ≠ 0) :
    (T⁻¹).map f = (T.map f)⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«CovGraph».«StepExpr».«inv_map'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_inv_map__7231143a2694
