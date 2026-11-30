-- Prove2me | Theorems.hex_90.hex_ac.Thm_Formalism_RepresentationBoundsCohomology_N1_wach_top_statement_holds
-- name    : Formalism.RepresentationBoundsCohomology.N1.wach_top_statement_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:25:47.193602+00:00
-- url     : https://prove2.me/theorems/90ac9203-0c76-494b-91a4-4e864130c72c
-- title:
--   N1: wach top statement holds
-- statement:
--   The N1 construction uses the wach top statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/WachTopStatementHolds.lean#L30-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/WachTopStatementHolds.lean#L30-L141

import Definitions.hex_12.hex_e5.Def_Formalism_WachLatticeTwists_WachProductBases_StatementTop
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Definitions.hex_51.hex_4b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ToWachModuleHolds
import Definitions.hex_c1.hex_0d.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_WachTopStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem Formalism.RepresentationBoundsCohomology.N1.wach_top_statement_holds : WachProductBasisTheorem := by sorry
