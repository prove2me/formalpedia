-- Prove2me | Theorems.hex_ae.hex_3d.Thm_Formalism_BasicNotions_CmpTie_local_comparison_of_comparison
-- name    : Formalism.BasicNotions.CmpTie.local_comparison_of_comparison
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:59:31.526274+00:00
-- url     : https://prove2.me/theorems/ae3d7e7c-2af6-5566-978c-d0533a386b0e
-- title:
--   Cmp Tie: local comparison of comparison
-- statement:
--   The Cmp Tie construction uses the local comparison of comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocalComparisonOfComparison.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocalComparisonOfComparison.lean#L51-L55

import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
import Definitions.hex_76.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonOfComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.BasicNotions.CmpTie.local_comparison_of_comparison (hC : Cmp l) (P : LocPrime l) (AI : LocAinf l P) :
    Nonempty (LocTied6 l P AI) → Nonempty (LocTied l P AI) := by sorry
