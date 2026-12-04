-- Prove2me | Theorems.hex_4b.hex_74.Thm_GlobalTheory_Hk3_intMat_of_psi
-- name    : GlobalTheory.Hk3.intMat_of_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:36:54.083497+00:00
-- url     : https://prove2.me/theorems/4b7460a7-070f-51a5-9271-da8026dd6ac5
-- title:
--   Hk3: int Mat of psi
-- statement:
--   The Hk3 construction uses the int Mat of psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalThetaPairExistence.lean#L141-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalThetaPairExistence.lean#L141-L176

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.intMat_of_psi {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : Formalism.UG.IsUnramInv ϖ σ q) {δ : L} (hδ : Valued.v δ = 1)
    {n n' : ℕ} {JS : GL (Fin n) L} {JT : GL (Fin n') L}
    (hJS : JS ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L)) (hJT : JT ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L))
    (ψ : AddChar L ℂ) (hne : ∃ a ∈ Formalism.UG.intL L, σ a = a ∧ ψ (ϖ⁻¹ * a) ≠ 1) (z : Matrix (Fin n') (Fin n) L)
    (hz : ∀ u ∈ intMatSub (L := L) n n', ψ (locH σ δ JS JT u z + σ (locH σ δ JS JT u z)) = 1) :
    z ∈ intMatSub (L := L) n n' := by sorry
