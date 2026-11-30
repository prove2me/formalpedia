-- Prove2me | Theorems.hex_bb.hex_cd.Thm_GlobalTheory_GoodDepthZero_main
-- name    : GlobalTheory.GoodDepthZero.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:32:40.998261+00:00
-- url     : https://prove2.me/theorems/bbcd4bd6-4e02-5a8c-9ffa-602143172773
-- title:
--   Good Depth Zero: main
-- statement:
--   The Good Depth Zero construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LpCharEtaBack.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LpCharEtaBack.lean#L47-L62

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChange
import Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsoLocAppendSingleton
import Definitions.hex_79.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistInvOfCharLawsMultOne
import Definitions.hex_b8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharEtaBack
import Theorems.hex_80.hex_ee.Thm_GlobalTheory_LocCongrRoad_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodDepthZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead

theorem GlobalTheory.GoodDepthZero.main : ∀ D : D7, Formalism.MainNotions.SumRepresentations.tie0 D → Formalism.MainNotions.SumRepresentations.ArchimedeanSignatureMatching D → Formalism.MainNotions.SumRepresentations.Conclusion41 D →
    (∀ (k : Fin 2) (v : D.nd.PlG k), IsSplitPl D.host (D.naut.plGw k v)) → Formalism.MainNotions.N.GlobalDatumDepthZeroCondition D := by sorry
