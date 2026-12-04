-- Prove2me | Theorems.hex_83.hex_c3.Thm_P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd
-- name    : P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:23.935562+00:00
-- url     : https://prove2.me/theorems/83c38eb6-eaeb-5cb2-9761-2ad9e0aaa283
-- title:
--   P2 M Global Theory Tw U Ker Move localization map  6332075e6ffd: P2 M Global Theory Tw U Ker Move localization map  6332075e6ffd
-- statement:
--   The P2 M Global Theory Tw U Ker Move localization map  6332075e6ffd construction uses the P2 M Global Theory Tw U Ker Move localization map  6332075e6ffd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelThetaAdmissibleLattices.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelThetaAdmissibleLattices.lean#L180-L185

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_70.hex_e1.Thm_P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
variable {W : Type} [AddCommGroup W] [Module D.host.E W] [Module (𝓞 D.host.E) W] [IsScalarTower (𝓞 D.host.E) D.host.E W]
  (f : W →ₗ[D.host.E] W)

theorem P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd (M M' : Submodule (𝓞 D.host.E) W) (hM : ∀ x ∈ M, f x ∈ M') (Q : HeightOneSpectrum (𝓞 D.host.E)) (x : W)
    (hx : x ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal M) : f x ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal M' := by sorry

alias «GlobalTheory».«TwU».«KerMove».«localization_map₂» := P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd
