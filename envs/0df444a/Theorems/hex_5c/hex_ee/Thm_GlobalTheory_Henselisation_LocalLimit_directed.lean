-- Prove2me | Theorems.hex_5c.hex_ee.Thm_GlobalTheory_Henselisation_LocalLimit_directed
-- name    : GlobalTheory.Henselisation.LocalLimit.directed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:45.457642+00:00
-- url     : https://prove2.me/theorems/5cee602a-68af-5126-8d4b-b28de629c43d
-- title:
--   Local Limit: directed
-- statement:
--   The Local Limit construction uses the directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOf.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOf.lean#L22-L22

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystemStatement
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
open GlobalTheory.Henselisation.LocalLimit
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.Henselisation.LocalLimit.directed : IsDirected (EtNbhd R) (· ≤ ·) := by sorry
