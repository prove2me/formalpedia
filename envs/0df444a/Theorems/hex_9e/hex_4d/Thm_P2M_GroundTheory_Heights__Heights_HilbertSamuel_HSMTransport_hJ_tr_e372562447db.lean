-- Prove2me | Theorems.hex_9e.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:39.780466+00:00
-- url     : https://prove2.me/theorems/9e4d8b37-74e3-548b-867e-51b69dcb2702
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport h J tr e372562447db: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport h J tr e372562447db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport h J tr e372562447db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport h J tr e372562447db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L510-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L510-L513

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db (d : HSMDatum D Ω κ) {B B' : Matrix (Ix κ) (Ix κ) ℚ} (hBB' : B * B' = 1) (hB'B : B' * B = 1)
    {c : ℕ} (hc : c ≠ 0) {M : Ix κ → Ix κ → ℤ} (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (z : Ix κ → ℂ) :
    matActC B z ∈ mcPts (ι := GlobalTheory κ) (d.J.map (subZ M)) ↔ z ∈ mcPts (ι := GlobalTheory κ) d.J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«hJ_tr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db
