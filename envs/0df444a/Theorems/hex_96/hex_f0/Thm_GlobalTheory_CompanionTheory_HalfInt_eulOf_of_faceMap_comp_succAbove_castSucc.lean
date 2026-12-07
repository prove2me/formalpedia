-- Prove2me | Theorems.hex_96.hex_f0.Thm_GlobalTheory_CompanionTheory_HalfInt_eulOf_of_faceMap_comp_succAbove_castSucc
-- name    : GlobalTheory.CompanionTheory.HalfInt.eulOf_of_faceMap_comp_succAbove_castSucc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:19.316908+00:00
-- url     : https://prove2.me/theorems/96f00f0d-8f3d-520a-b7e9-53e17dcf5741
-- title:
--   Half Int: eul Of of face Map comp succ Above cast Succ
-- statement:
--   The Half Int construction uses the eul Of of face Map comp succ Above cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulOfOfFaceMapCompSuccAboveCastSucc.lean#L13-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulOfOfFaceMapCompSuccAboveCastSucc.lean#L13-L103

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ce.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulOfOfFaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt

theorem GlobalTheory.CompanionTheory.HalfInt.eulOf_of_faceMap_comp_succAbove_castSucc : E1 → faceMap_comp_succAbove_castSucc → E2 → E3 → EulOf := by sorry
