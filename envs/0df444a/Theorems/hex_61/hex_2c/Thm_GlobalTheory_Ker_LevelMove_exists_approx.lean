-- Prove2me | Theorems.hex_61.hex_2c.Thm_GlobalTheory_Ker_LevelMove_exists_approx
-- name    : GlobalTheory.Ker.LevelMove.exists_approx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:25:33.073003+00:00
-- url     : https://prove2.me/theorems/612cf7fd-6afa-595e-9dde-e8ffe3574cda
-- title:
--   Level Move: exists approx
-- statement:
--   The Level Move construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilPairLevelTrivialMapsLevelVector.lean#L117-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilPairLevelTrivialMapsLevelVector.lean#L117-L135

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_a2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLawsStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevelStatement
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransportStatement
import Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinitePointsCarryLatticeVacuumToMovedVacuumStatement
import Definitions.hex_62.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DefiniteGroupVacuumPhaseIndependentOfLatticeStatement
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevelStatement
import Definitions.hex_7b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilPairLevelTrivialMapsLevelVector
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevelMove
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.Ker.LevelMove.exists_approx (C : Ctx S T) {Λ : Lt D.host.E S.rank} {L : Lt D.host.E T.rank}
    (hΛ : Λ.FG ∧ Submodule.span D.host.E (Λ : Set (Fin S.rank → D.host.E)) = ⊤)
    (hL : L.FG ∧ Submodule.span D.host.E (L : Set (Fin T.rank → D.host.E)) = ⊤)
    {f : WO S T → ℂ} (hf : C.IsTh f) {u : WO S T} (hu : u ∈ hatA S T (tens Λ L)) {M : ℕ} (hM : 0 < M) :
    ∃ y ∈ tens Λ L, ∃ u' ∈ hatA S T (tens Λ L), u = finW S T y + M • u' ∧
      C.rho (-finW S T y) f = C.rho (-u) f := by sorry
