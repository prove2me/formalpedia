-- Prove2me | Theorems.hex_84.hex_03.Thm_PositivityTheory_ThK_inertof_proof_k
-- name    : PositivityTheory.ThK.inertof_proof_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:01.339179+00:00
-- url     : https://prove2.me/theorems/8403397a-f69a-598e-8dc4-3e291cefaa9a
-- title:
--   Th K: inertof proof k
-- statement:
--   The Th K construction uses the inertof proof k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/InertofProofK.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/InertofProofK.lean#L12-L20

import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_93.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LocRepExK
import Definitions.hex_b3.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_InertofProofK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PositivityTheory PositivityTheory.ThK
open NumberField IsDedekindDomain GlobalTheory.AdelicU

theorem PositivityTheory.ThK.inertof_proof_k : _root_.PositivityTheory.ThK.InertOf_k := by sorry
