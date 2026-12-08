-- Prove2me | Theorems.hex_a5.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_testFlatAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.testFlatAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:21:37.383332+00:00
-- url     : https://prove2.me/theorems/a5262710-aa24-5a9e-8ea5-067466718090
-- title:
--   Pf: test Flat At
-- statement:
--   The Pf construction uses the test Flat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/TestFlat.lean#L141-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/TestFlat.lean#L141-L158

import Definitions.hex_22.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MulMatQOne
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility TF
open Formalism.L2.G.Model (dE dual_edgeBasis pQ_ne edgeBasis dual_edge Th0)

theorem Formalism.MainNotions.ColumnSystems.Pf.testFlatAt : TestFlatAt := by sorry
