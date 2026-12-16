-- Prove2me | Theorems.hex_6c.hex_f6.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_match_idx
-- name    : GlobalTheory.Mem.Col2.TC.ChTw.Match.match_idx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:05:21.577283+00:00
-- url     : https://prove2.me/theorems/6cf6ad04-39e6-5865-978d-bc41b5a20971
-- title:
--   Match: match idx
-- statement:
--   The Match construction uses the match idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatchTupleChartMemberChart.lean#L17-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatchTupleChartMemberChart.lean#L17-L110

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditionsStatement
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLatticeStatement
import Definitions.hex_5f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistLocalConditionConjIffFrameChangeTrivialStatement
import Definitions.hex_cb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndexStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicLiftTypePrimeReductionsStatement
import Definitions.hex_24.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReferenceClassMatchingCouplingCosetStatement
import Definitions.hex_9a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatchTupleChartMemberChart
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.Col2.TC.ChTw.Match.match_idx : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (u : B.Word) (a : I.ι) (Q : Finset (HeightOneSpectrum (𝓞 B.host.F))) (i : ℕ), i ≤ B.R.m → 1 ≤ i → i < B.R.m → (∀ v, v ∈ Q ↔ I.UnderQ a v) → ∃ (c0f : GlobalTheory.Mem.Col2.TC.ChTw.Chart I u a i → (I.stp u I.mu0 i).Cl) (t : GlobalTheory.Mem.Col2.TC.ChTw.Chart I u a i → GA B (B.R.N i)), (∀ β, ∃ p : DecoF B.fields.E (B.R.N i) ∅ ∅ ∅, PtOf (t β) p ∧ p.deco.1.N = stdLat B.fields.E (B.R.N i)) ∧ (∀ β (v : HeightOneSpectrum (𝓞 B.host.F)), ((B.T u : 𝓞 B.host.F) ∈ v.asIdeal ∨ ∀ j, (B.host.g j : 𝓞 B.host.F) ∉ v.asIdeal) → bc (prV (E := B.host.E) v) (t β) = 1) ∧ (a = I.mu0 → ∀ β, t β = 1) ∧ ∀ β, ∃ c, GlobalTheory.Mem.Col2.TC.ChTw.chartOf I u a i c = β ∧ ∀ s : GA B (B.R.N i), (∀ v ∈ Q, bc (prV (E := B.host.E) v) s = 1) → (∀ κ, GlobalTheory.Mem.Col2.TC.ChTw.LocMv I u a i c ((t β)⁻¹ * s * t β) κ → ∃ κ0, GlobalTheory.Mem.Col2.TC.ChTw.LocMv I u I.mu0 i (c0f β) s κ0 ∧ (I.stp u a i).chr c.1 κ = (I.stp u I.mu0 i).chr (c0f β).1 κ0) ∧ (∀ κ0, GlobalTheory.Mem.Col2.TC.ChTw.LocMv I u I.mu0 i (c0f β) s κ0 → ∃ κ, GlobalTheory.Mem.Col2.TC.ChTw.LocMv I u a i c ((t β)⁻¹ * s * t β) κ) := by sorry
