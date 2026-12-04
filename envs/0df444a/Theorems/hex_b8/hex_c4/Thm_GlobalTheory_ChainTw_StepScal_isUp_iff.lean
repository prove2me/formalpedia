-- Prove2me | Theorems.hex_b8.hex_c4.Thm_GlobalTheory_ChainTw_StepScal_isUp_iff
-- name    : GlobalTheory.ChainTw.StepScal.isUp_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:16:41.470481+00:00
-- url     : https://prove2.me/theorems/b8c4b74a-df96-5981-912d-decd36fc1423
-- title:
--   Step Scal: is Up iff
-- statement:
--   The Step Scal construction uses the is Up iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainStepScalarsOfRealisation.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainStepScalarsOfRealisation.lean#L69-L82

import Mathlib
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointExistsUniqueOfPosDef
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainStepScalarsOfRealisation
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_succ
import Theorems.hex_64.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars (EigSys rowPart badPl IsLValue IsIP IsUp topStep IsUpTop reached reached_zero reached_succ StepScalar TopScalar ScalarsWith Scalars)
open GlobalTheory GlobalTheory.ChainTw
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.ChainTw.StepScal
open GlobalTheory.ChainOnto

theorem GlobalTheory.ChainTw.StepScal.isUp_iff (R : RealDat D A Ks) (hIP : IPDict R) {t : T} {k : ℕ} (hk : k + 1 < D.R.m)
    {ipD ip ipD' ip'} (hm : IsMet (comR R t) (stY R t k) ipD ip) (hm' : IsMet (comR R t) (stY R t (k + 1)) ipD' ip')
    (U : (stY R t k).CC (comR R t)) (X : (stY R t (k + 1)).CC (comR R t)) :
    IsUp R t k (PiTensorProduct.lift.symm U.1) (PiTensorProduct.lift.symm X.1) ↔
      ∀ y, ip' y X = ip ((stepY R t k).io y) U := by sorry
