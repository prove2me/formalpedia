-- Prove2me | Theorems.hex_c6.hex_57.Thm_UpperTheory_TP_splitFree_k
-- name    : UpperTheory.TP.splitFree_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:56.376973+00:00
-- url     : https://prove2.me/theorems/c657c7e6-307c-5f0c-931f-6b13985e9856
-- title:
--   TP: split Free k
-- statement:
--   The TP construction uses the split Free k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/TPGSplitFree.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/TPGSplitFree.lean#L182-L187

import Definitions.hex_f1.hex_48.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_SplitFree
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_53.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ThetaBasicK
import Definitions.hex_0e.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ItemsKcoinvPfDict
import Definitions.hex_e8.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ActsExK
import Definitions.hex_0c.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SplitModelK
import Definitions.hex_9b.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationPackage
import Definitions.hex_70.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TPGSplitFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

theorem UpperTheory.TP.splitFree_k :
    _root_.GlobalTheory.ThK.Dbl.SplitModel_k := by sorry
