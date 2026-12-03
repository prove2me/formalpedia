-- Prove2me | Theorems.hex_cb.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_tauLL_of_K
-- name    : Formalism.L2.GlobalTheoryTheory.tauLL_of_K
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:43:30.600058+00:00
-- url     : https://prove2.me/theorems/cb596602-27c5-5cd4-8274-96c62b46d6bb
-- title:
--   Global Theory Theory: tau LL of K
-- statement:
--   The Global Theory Theory construction uses the tau LL of K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L24-L26

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField

theorem Formalism.L2.GlobalTheoryTheory.tauLL_of_K (D : D7) (τ : D.what₂.Tau) {x : D.host.E} (hx : x ∈ D.host.K) : tauLL D τ x = D.embE x := by sorry
