-- Prove2me | Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_matActC_mem_mcPts_iff_f32e8931f314
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_matActC_mem_mcPts_iff_f32e8931f314
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:22.503248+00:00
-- url     : https://prove2.me/theorems/c8a874ee-9397-54c4-8344-813e29f3850e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mat Act C mem mc Pts iff f32e8931f314: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mat Act C mem mc Pts iff f32e8931
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mat Act C mem mc Pts iff f32e8931f314 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mat Act C mem mc Pts iff f32e8931f314 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L505-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L505-L508

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_matActC_mem_mcPts_iff_f32e8931f314 (d : HSMDatum D Ω κ) {B : Matrix (Ix κ) (Ix κ) ℚ} (hB : IsInvMat B) (z : Ix κ → ℂ) :
    matActC B z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ (matAct B d.x)) ↔ z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«matActC_mem_mcPts_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_matActC_mem_mcPts_iff_f32e8931f314
