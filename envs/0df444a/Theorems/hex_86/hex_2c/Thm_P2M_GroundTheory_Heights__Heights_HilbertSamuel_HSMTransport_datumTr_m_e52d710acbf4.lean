-- Prove2me | Theorems.hex_86.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_datumTr_m_e52d710acbf4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_datumTr_m_e52d710acbf4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:40.136552+00:00
-- url     : https://prove2.me/theorems/862cc843-feb2-55a6-bfee-6eb5c14ecfef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport datum Tr m e52d710acbf4: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport datum Tr m e52d710acbf4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport datum Tr m e52d710acbf4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport datum Tr m e52d710acbf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L596-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L596-L605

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_datumTr_m_e52d710acbf4 (d : HSMDatum D Ω κ) (B B' : Matrix (Ix κ) (Ix κ) ℚ) (hBB' : B * B' = 1)
    (hB'B : B' * B = 1) (hB : IsInvMat B) (c : ℕ) (hc : c ≠ 0) (M : Ix κ → Ix κ → ℤ)
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (x' : Ix κ → Ω) (hx' : matAct B d.x = x')
    (J' : Ideal (MRing (GlobalTheory κ))) (hhom : IsMultiHomogIdeal (ι := GlobalTheory κ) J') (hnd : ¬ J' ≤ coordIdeal ℤ x')
    (hPx : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x') ↔ z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x))
    (hJ' : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) J' ↔ z ∈ mcPts (ι := GlobalTheory κ) d.J)
    (harith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x') (D + 1)) (z : Ix κ → ℂ) :
    (datumTr d B B' hBB' hB'B hB c hc M hM x' hx' J' hhom hnd hPx hJ' harith).m.ρ (matActC B z) = d.m.ρ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«datumTr_m» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_datumTr_m_e52d710acbf4
