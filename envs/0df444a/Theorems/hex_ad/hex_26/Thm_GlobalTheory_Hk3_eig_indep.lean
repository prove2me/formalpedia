-- Prove2me | Theorems.hex_ad.hex_26.Thm_GlobalTheory_Hk3_eig_indep
-- name    : GlobalTheory.Hk3.eig_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:40:47.842806+00:00
-- url     : https://prove2.me/theorems/ad265bc3-ff99-5784-a991-860c070eb4b0
-- title:
--   Hk3: eig indep
-- statement:
--   The Hk3 construction uses the eig indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalThetaPairExistence.lean#L178-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalThetaPairExistence.lean#L178-L208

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

theorem GlobalTheory.Hk3.eig_indep {M : Type} [AddCommGroup M] [Module ℂ M] {ι U : Type} [DecidableEq ι]
    (T : U → Module.End ℂ M) (χ : ι → U → ℂ) (v : ι → M) (hv : ∀ i u, T u (v i) = χ i u • v i)
    (s : Finset ι) (hχ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ u, χ i u ≠ χ j u) :
    ∀ C : ι → ℂ, ∑ i ∈ s, C i • v i = 0 → ∀ i ∈ s, C i • v i = 0 := by sorry
