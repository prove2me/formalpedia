-- Prove2me | Theorems.hex_cd.hex_9f.Thm_GlobalTheory_CompanionTheory_LCSecFub_secFub_of_secJ
-- name    : GlobalTheory.CompanionTheory.LCSecFub.secFub_of_secJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:45.874325+00:00
-- url     : https://prove2.me/theorems/cd9fc641-e54d-5fe1-9f57-7e68c9f66be5
-- title:
--   LCSec Fub: sec Fub of sec J
-- statement:
--   The LCSec Fub construction uses the sec Fub of sec J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondFubini.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondFubini.lean#L8-L18

import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCSecFub
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.LCSecFub.secFub_of_secJ : Ad3.K.LC.B.SecJ → Ad3.K.LC.B.SecFub := by sorry
