-- Prove2me | Theorems.hex_77.hex_da.Thm_P2M_GlobalTheory_SplitLinear_off_norm__d86d987c8bdb
-- name    : P2M_GlobalTheory_SplitLinear_off_norm__d86d987c8bdb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:49.744767+00:00
-- url     : https://prove2.me/theorems/77da5b30-ff80-5d8b-8054-295c925f0f9b
-- title:
--   P2 M Global Theory Split Linear off norm  d86d987c8bdb: P2 M Global Theory Split Linear off norm  d86d987c8bdb
-- statement:
--   The P2 M Global Theory Split Linear off norm  d86d987c8bdb construction uses the P2 M Global Theory Split Linear off norm  d86d987c8bdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMatrixLattice.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMatrixLattice.lean#L259-L263

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm

theorem P2M_GlobalTheory_SplitLinear_off_norm__d86d987c8bdb {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (hf : Function.Injective f) {ε n : A} {b z : R}
    (h1 : b = f ε) (h2 : f n = z) (h : (1 - b) * z = 1 - b) : (1 - ε) * n = 1 - ε := by sorry

alias «GlobalTheory».«SplitLinear».«off_norm'» := P2M_GlobalTheory_SplitLinear_off_norm__d86d987c8bdb
