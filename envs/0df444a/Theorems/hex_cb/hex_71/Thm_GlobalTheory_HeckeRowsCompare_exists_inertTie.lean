-- Prove2me | Theorems.hex_cb.hex_71.Thm_GlobalTheory_HeckeRowsCompare_exists_inertTie
-- name    : GlobalTheory.HeckeRowsCompare.exists_inertTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:22:00.481282+00:00
-- url     : https://prove2.me/theorems/cb71e2bd-d563-5049-bb5f-8c8c51a36d72
-- title:
--   Hecke Rows Compare: exists inert Tie
-- statement:
--   The Hecke Rows Compare construction uses the exists inert Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L351-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L351-L358

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.HeckeRowsCompare.exists_inertTie (hC : R.Char F) : ∃ TI, IndefiniteRowSideFullHecke.InertLocalIndices.InertTie R TI := by sorry
