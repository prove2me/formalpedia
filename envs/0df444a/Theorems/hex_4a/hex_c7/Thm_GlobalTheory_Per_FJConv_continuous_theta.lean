-- Prove2me | Theorems.hex_4a.hex_c7.Thm_GlobalTheory_Per_FJConv_continuous_theta
-- name    : GlobalTheory.Per.FJConv.continuous_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:32:48.705758+00:00
-- url     : https://prove2.me/theorems/4ac70fd2-16ff-5332-935c-7959089bd82e
-- title:
--   FJConv: continuous theta
-- statement:
--   The FJConv construction uses the continuous theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicIteratedIntegrability.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicIteratedIntegrability.lean#L31-L45

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuousStatement
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FJConv

theorem GlobalTheory.Per.FJConv.continuous_theta {D : D7} {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) {L A B : HSp D}
    {ι : A.V →ₗ[D.host.E] B.V} (d : FJDat L A B ι) (hr : 1 < A.rank) (hψ : Continuous Wl.ψ) (Φ : X.Sch L A) :
    Continuous fun q : GA D A × GA D B => d.theta Wl.ψ (omZ Wl L A Φ) q.2 q.1 := by sorry
