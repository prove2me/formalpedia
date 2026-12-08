-- Prove2me | Theorems.hex_d9.hex_5e.Thm_P2M_Formalism_L2_KerInert_AlgGrP_U_thZero_algEnt__44ed42e272d2
-- name    : P2M_Formalism_L2_KerInert_AlgGrP_U_thZero_algEnt__44ed42e272d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:09:53.311423+00:00
-- url     : https://prove2.me/theorems/d95e7deb-2297-5c81-8ca0-de89a374b7a7
-- title:
--   P2 M Formalism L2 Ker Inert Alg Gr P U th Zero alg Ent  44ed42e272d2: P2 M Formalism L2 Ker Inert Alg Gr P U th Zero alg Ent  44ed42e272d2
-- statement:
--   The P2 M Formalism L2 Ker Inert Alg Gr P U th Zero alg Ent  44ed42e272d2 construction uses the P2 M Formalism L2 Ker Inert Alg Gr P U th Zero alg Ent  44ed42e272d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/DegreeLeOfCoeffProdNe.lean#L118-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/DegreeLeOfCoeffProdNe.lean#L118-L133

import Definitions.hex_19.hex_61.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgGr
import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_d6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_JetsInOfOneVariable
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e3.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_FrobeniusExtensionOnInclusion
import Definitions.hex_3a.hex_45.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_DegreeLeOfCoeffProdNe
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv)
open Formalism.L2.KerInert.AlgGrP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem P2M_Formalism_L2_KerInert_AlgGrP_U_thZero_algEnt__44ed42e272d2 (h : ThMMTransAlgPrime) (B : Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (N N' : ℕ) (s : Formalism.MainNotions.TaylorLogMetric.VC D N N')
    (hs : Formalism.MainNotions.TaylorLogMetric.TorsPrime D p (Formalism.MainNotions.TaylorLogMetric.La D B.tor (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) s) :
    AlgEnt D (Formalism.MainNotions.TaylorLogMetric.U D B.tor s (B.thZero N N')) := by sorry

alias «Formalism».«L2».«KerInert».«AlgGrP».«U_thZero_algEnt'» := P2M_Formalism_L2_KerInert_AlgGrP_U_thZero_algEnt__44ed42e272d2
