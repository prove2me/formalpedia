-- Prove2me | Theorems.hex_6d.hex_77.Thm_GlobalTheory_CompanionTheory_SoCoinvNarrow_soCoinv_of
-- name    : GlobalTheory.CompanionTheory.SoCoinvNarrow.soCoinv_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:52:39.288984+00:00
-- url     : https://prove2.me/theorems/6d778538-39f9-5d6d-bdb2-6c2681977f23
-- title:
--   So Coinv Narrow: so Coinv of
-- statement:
--   The So Coinv Narrow construction uses the so Coinv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SoCoinvOfNarrow.lean#L197-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SoCoinvOfNarrow.lean#L197-L245

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_bf.hex_a4.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_TopOfMap
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SoCoinvOfNarrow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_14.hex_3b.Thm_PositivityTheory_KCo_soCoinv_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SoCoinvNarrow
open PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.CompanionTheory.SoCoinvNarrow.soCoinv_of (NB : NarrowBernstein) (hD : DictSt) (hK : GlobalTheory.ThK.KFin) :
    PositivityTheory.ThKF.SoCoinv := by sorry
