-- Prove2me | Theorems.hex_72.hex_f6.Thm_GlobalTheory_SmallExact_rayLe
-- name    : GlobalTheory.SmallExact.rayLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:59:15.140148+00:00
-- url     : https://prove2.me/theorems/72f6fd05-e331-518a-8be9-b419acf8aa3e
-- title:
--   Small Exact: ray Le
-- statement:
--   The Small Exact construction uses the ray Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SmallFrameAtColumn.lean#L46-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SmallFrameAtColumn.lean#L46-L95

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
import Definitions.hex_fd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompleteSplittingCompositumDegreeOnePrime
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldComp
import Definitions.hex_d9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmallFrameAtColumn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2
  GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SmallExact

theorem GlobalTheory.SmallExact.rayLe : ∀ (K E L Ω : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra K E] [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] [Field Ω]
    [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] (n : ℕ), 0 < n →
    GlobalTheory.FieldSize.IsRay L (Ideal.span {(n : 𝓞 K)}) → ∀ (R : IntermediateField E Ω) [NumberField R] [IsAbelianGalois E R],
    GlobalTheory.FieldSize.IsRay R (Ideal.span {(n : 𝓞 E)}) → ∀ (j : L →ₐ[K] Ω) (x : L), j x ∈ R := by sorry
