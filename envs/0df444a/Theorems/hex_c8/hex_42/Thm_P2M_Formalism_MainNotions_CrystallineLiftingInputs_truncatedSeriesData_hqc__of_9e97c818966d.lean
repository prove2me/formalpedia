-- Prove2me | Theorems.hex_c8.hex_42.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hqc__of_9e97c818966d
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hqc__of_9e97c818966d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:31:48.22164+00:00
-- url     : https://prove2.me/theorems/c8423ebf-a3a7-582e-bc96-03ec28888318
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data hqc  of 9e97c818966d: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data hqc  of 9e97c818966d
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data hqc  of 9e97c818966d construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data hqc  of 9e97c818966d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerMulOfConstantCoeffZero.lean#L281-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerMulOfConstantCoeffZero.lean#L281-L294

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hqc__of_9e97c818966d [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) :
    ∀ i (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
      algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0 := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«hqc'_of» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hqc__of_9e97c818966d
