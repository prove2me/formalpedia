-- Prove2me | Theorems.hex_aa.hex_f6.Thm_GlobalTheory_T_LatticeSmallGeneration
-- name    : GlobalTheory.T.LatticeSmallGeneration
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:12:52.409985+00:00
-- url     : https://prove2.me/theorems/aaf6f1fc-7dd1-59d0-ae03-89898874f04c
-- title:
--   T: Lattice Small Generation
-- statement:
--   The T construction uses the Lattice Small Generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSmallGenerationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSmallGenerationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGeneration
import Definitions.hex_ab.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvOfRoot
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGenerationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.LatticeSmallGeneration : GlobalTheory.BigOn.Exp.LatSmallGen := by sorry
