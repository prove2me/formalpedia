-- Prove2me | Theorems.hex_d7.hex_00.Thm_GlobalTheory_NL_DefectTorsion_mem_X_invN
-- name    : GlobalTheory.NL.DefectTorsion.mem_X_invN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:22:05.278502+00:00
-- url     : https://prove2.me/theorems/d700e272-141b-5675-9aa7-9db41ee17d1e
-- title:
--   Defect Torsion: mem X inv N
-- statement:
--   The Defect Torsion construction uses the mem X inv N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DefectTorsionSecondCohomologyKernel.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DefectTorsionSecondCohomologyKernel.lean#L109-L117

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem GlobalTheory.NL.DefectTorsion.mem_X_invN (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) (hx : a • x ∈ aN W T W.X) :
    x ∈ (invN W T a).map (smulA W T W.X) := by sorry
