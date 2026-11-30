-- Prove2me | Theorems.hex_4c.hex_af.Thm_GlobalTheory_Henselisation_etNbhd_isDirected
-- name    : GlobalTheory.Henselisation.etNbhd_isDirected
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:44.858007+00:00
-- url     : https://prove2.me/theorems/4caf258b-3fec-51aa-a7f4-982258e21358
-- title:
--   Henselisation: et Nbhd is Directed
-- statement:
--   The Henselisation construction uses the et Nbhd is Directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNeighbourhoodLocalRingIsDirected.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNeighbourhoodLocalRingIsDirected.lean#L9-L30

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_a6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open scoped TensorProduct
open GlobalTheory GlobalTheory.Henselisation

theorem GlobalTheory.Henselisation.etNbhd_isDirected (R : Type) [CommRing R] [IsLocalRing R] :
    IsDirected (EtNbhd R) (· ≤ ·) := by sorry
