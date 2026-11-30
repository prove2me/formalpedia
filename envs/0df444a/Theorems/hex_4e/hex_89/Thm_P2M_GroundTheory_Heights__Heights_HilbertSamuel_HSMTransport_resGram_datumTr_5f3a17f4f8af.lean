-- Prove2me | Theorems.hex_4e.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_datumTr_5f3a17f4f8af
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_datumTr_5f3a17f4f8af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:22.32654+00:00
-- url     : https://prove2.me/theorems/4e89d5b4-4e9b-5845-b69c-58eb947d8d96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport res Gram datum Tr 5f3a17f4f8af: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport res Gram datum Tr 5f3a17f4f8af
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport res Gram datum Tr 5f3a17f4f8af construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport res Gram datum Tr 5f3a17f4f8af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L577-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L577-L594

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_datumTr_5f3a17f4f8af (d : HSMDatum D Ω κ) (B B' : Matrix (Ix κ) (Ix κ) ℚ) (hBB' : B * B' = 1)
    (hB'B : B' * B = 1) (hB : IsInvMat B) (c : ℕ) (hc : c ≠ 0) (M : Ix κ → Ix κ → ℤ)
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (x' : Ix κ → Ω) (hx' : matAct B d.x = x')
    (J' : Ideal (MRing (GlobalTheory κ))) (hhom : IsMultiHomogIdeal (ι := GlobalTheory κ) J') (hnd : ¬ J' ≤ coordIdeal ℤ x')
    (hPx : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x') ↔ z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x))
    (hJ' : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) J' ↔ z ∈ mcPts (ι := GlobalTheory κ) d.J)
    (harith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x') (D + 1)) (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ) :
    resGram (datumTr d B B' hBB' hB'B hB c hc M hM x' hx' J' hhom hnd hPx hJ' harith) n b = resGram d n fun k => matSubst B (b k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«resGram_datumTr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_datumTr_5f3a17f4f8af
