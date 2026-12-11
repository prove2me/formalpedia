-- Prove2me | Theorems.hex_84.hex_c6.Thm_GlobalTheory_CompanionTheory_SiegelRed_siegelSetUnitary
-- name    : GlobalTheory.CompanionTheory.SiegelRed.siegelSetUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:43:04.16705+00:00
-- url     : https://prove2.me/theorems/84c66781-44f1-5022-bc2f-b1e60baca3a7
-- title:
--   Siegel Red: siegel Set Unitary
-- statement:
--   The Siegel Red construction uses the siegel Set Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SiegelSetUnitary.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SiegelSetUnitary.lean#L29-L30

import Mathlib
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_35.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactIwasawa
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Definitions.hex_4e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompactStatement
import Definitions.hex_a5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExistsStatement
import Definitions.hex_53.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBoundStatement
import Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecayStatement
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelRed

theorem GlobalTheory.CompanionTheory.SiegelRed.siegelSetUnitary : GlobalTheory.Published.SiegelSetUnitary := by sorry
