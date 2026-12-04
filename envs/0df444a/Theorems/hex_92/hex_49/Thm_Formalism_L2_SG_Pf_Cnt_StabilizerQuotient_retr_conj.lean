-- Prove2me | Theorems.hex_92.hex_49.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_retr_conj
-- name    : Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.retr_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:56:15.597858+00:00
-- url     : https://prove2.me/theorems/9249ad71-7c0b-53b9-9ecd-e90dd76de86d
-- title:
--   Stabilizer Quotient: retr conj
-- statement:
--   The Stabilizer Quotient construction uses the retr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/IsometryFixFlagAnisotropicVectorOfFixFrame.lean#L801-L822
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/IsometryFixFlagAnisotropicVectorOfFixFrame.lean#L801-L822

import Mathlib
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.retr_conj {X : Submodule D.host.E (VS D).V} {Λ : Submodule (𝓞 D.host.E) (VS D).V} {z : (VS D).V}
    (δ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hX : ∀ x ∈ X, δ x ∈ X) (hX' : ∀ x ∈ X, δ.symm x ∈ X) (hz : δ z = z)
    (P0 : (VS D).V →ₗ[D.host.E] (VS D).V) (hid : ∀ x ∈ X, P0 x = x) (hran : ∀ y, P0 y ∈ X)
    (hint : Formalism.MainNotions.BridgeLemma.LInt Λ P0) (hP0z : P0 z = 0) :
    (∀ x ∈ X, ((δ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ P0 ∘ₗ (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V)) x = x) ∧
    (∀ y, ((δ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ P0 ∘ₗ (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V)) y ∈ X) ∧
    Formalism.MainNotions.BridgeLemma.LInt (Formalism.HermitianLatticesTheory.gmap δ Λ)
      ((δ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ P0 ∘ₗ (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V)) ∧
    ((δ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ P0 ∘ₗ (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V)) z = 0 := by sorry
