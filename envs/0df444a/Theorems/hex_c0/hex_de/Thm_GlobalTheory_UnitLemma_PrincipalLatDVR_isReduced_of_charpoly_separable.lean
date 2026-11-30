-- Prove2me | Theorems.hex_c0.hex_de.Thm_GlobalTheory_UnitLemma_PrincipalLatDVR_isReduced_of_charpoly_separable
-- name    : GlobalTheory.UnitLemma.PrincipalLatDVR.isReduced_of_charpoly_separable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:10:54.608583+00:00
-- url     : https://prove2.me/theorems/c0de0d4c-ce3d-4711-b3a4-dd6f6c6847dc
-- title:
--   Principal Lat DVR: is Reduced of charpoly separable
-- statement:
--   The Principal Lat DVR construction uses the is Reduced of charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqSubmoduleMulLeftImageIntegralClosureOfSeparabl.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqSubmoduleMulLeftImageIntegralClosureOfSeparabl.lean#L14-L33

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_9a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqMulIntegralClosureOfSeparableInvolutionAlgebra
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfCharpolySeparableInvolution
import Definitions.hex_0d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDvdPowFinrankOfAevalEqZero
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqSubmoduleMulLeftImageIntegralClosureOfSeparabl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.PrincipalLatDVR

theorem GlobalTheory.UnitLemma.PrincipalLatDVR.isReduced_of_charpoly_separable {E A : Type} [Field E] [CommRing A] [Algebra E A]
    [Module.Finite E A] (g : A) (hP : (LinearMap.mulLeft E g).charpoly.Separable) :
    IsReduced A := by sorry
