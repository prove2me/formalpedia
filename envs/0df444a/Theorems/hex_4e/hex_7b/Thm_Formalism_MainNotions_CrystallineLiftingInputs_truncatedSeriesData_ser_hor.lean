-- Prove2me | Theorems.hex_4e.hex_7b.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_ser_hor
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.ser_hor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:29.049481+00:00
-- url     : https://prove2.me/theorems/4e7b46a5-11a3-5434-9e0b-a1f088b8a7a3
-- title:
--   truncated Series Data: ser hor
-- statement:
--   The truncated Series Data construction uses the ser hor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1236-L1283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1236-L1283

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.ser_hor (hinj : Function.Injective (algebraMap O LL)) (hl : 2 ≤ PD.p) (T : LocLat G Qp LL O)
    (i : ZMod n) {d : ℕ} {b : Fin d → W.DD T} (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T i b) (k : Fin d)
    {sol : ℕ → Fin d → LL} (hsol : Formalism.MainNotions.LiftingTheory.IsSol W T i b 0 sol) (hs0 : sol 0 = Pi.single k 1)
    (sh : ℕ → Fin d → O) (hsh : ∀ y m, algebraMap O LL (sh y m) = (PD.p : LL) ^ Ex PD.p y * sol y m) :
    Formalism.MainNotions.CrystallineLiftingInputs.IsSer W T i (b k) (cH W T b sh) := by sorry
