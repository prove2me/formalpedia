-- Prove2me | Theorems.hex_c4.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LemB_finrank_delSqZ
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.finrank_delSqZ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:42:15.631643+00:00
-- url     : https://prove2.me/theorems/c45eed13-c8e0-522c-9714-c12ee140a87f
-- title:
--   Lem B: finrank del Sq Z
-- statement:
--   The Lem B construction uses the finrank del Sq Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/DuCount.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/DuCount.lean#L57-L59

import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open MvPolynomial

theorem Formalism.L2.GlobalTheoryTheory.LemB.finrank_delSqZ {N : ℕ} (lam : Formalism.BasicNotions.DomWeight N) :
    Module.finrank ℤ (Formalism.BasicNotions.delSq ℤ N lam) = Nat.card (Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) := by sorry
