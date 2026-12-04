-- Prove2me | Theorems.hex_ac.hex_2e.Thm_GlobalTheory_GeoActRoad_exists_root
-- name    : GlobalTheory.GeoActRoad.exists_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:03:30.168713+00:00
-- url     : https://prove2.me/theorems/ac2e83c8-eec6-5fa2-a80a-aa88c1cc6d01
-- title:
--   Geo Act Road: exists root
-- statement:
--   The Geo Act Road construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UpperLeftBlockEqSubmatrixOfRankEq.lean#L133-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UpperLeftBlockEqSubmatrixOfRankEq.lean#L133-L151

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LevelGroupLifts
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_ed.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMemCuspFormsOfActionLaws
import Definitions.hex_68.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelActionCuspFormRepresentation
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphism
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoActRoad
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.GeoActRoad.exists_root {L : LevCh D T0} {μ0 : T0} (hL : L.Is μ0) (i : Fin D.R.m) {g : Formalism.L2.DIV.G0 L.Pg D.R.r} {k : GA D (Wc D i)}
    (hk : IsLevelLift (Wc D i) (L.βW i) (L.datWp i L.triv) g k) :
    ∃ x, FinUnit x ∧ IsDetRoot (Wc D i) k x ∧
      (∏ P : L.Pg, ((L.chi ((i : ℕ) + 1) P.1 (Matrix.GeneralLinearGroup.det (g P)) : ℂˣ) : ℂ)) *
        ((L.mu0 ((i : ℕ) + 1) x : Circle) : ℂ) = 1 := by sorry
