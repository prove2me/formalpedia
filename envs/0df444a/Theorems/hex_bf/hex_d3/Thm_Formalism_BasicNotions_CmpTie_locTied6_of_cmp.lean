-- Prove2me | Theorems.hex_bf.hex_d3.Thm_Formalism_BasicNotions_CmpTie_locTied6_of_cmp
-- name    : Formalism.BasicNotions.CmpTie.locTied6_of_cmp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:58:44.395144+00:00
-- url     : https://prove2.me/theorems/bfd30c6e-81ae-57b9-a7c9-3f6a8b16a8ad
-- title:
--   Cmp Tie: loc Tied6 of cmp
-- statement:
--   The Cmp Tie construction uses the loc Tied6 of cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocTied6OfCmp.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocTied6OfCmp.lean#L44-L48

import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp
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

theorem Formalism.BasicNotions.CmpTie.locTied6_of_cmp (hC : Cmp l) (P : LocPrime l) (AI : LocAinf l P) :
    Nonempty (LocTied l P AI) → Nonempty (LocTied6 l P AI) := by sorry
