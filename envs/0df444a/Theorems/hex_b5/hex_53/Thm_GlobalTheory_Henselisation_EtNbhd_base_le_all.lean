-- Prove2me | Theorems.hex_b5.hex_53.Thm_GlobalTheory_Henselisation_EtNbhd_base_le_all
-- name    : GlobalTheory.Henselisation.EtNbhd.base_le_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:42.674133+00:00
-- url     : https://prove2.me/theorems/b553368b-42c1-53a8-aba9-9a614e1c6ed7
-- title:
--   Et Nbhd: base le all
-- statement:
--   The Et Nbhd construction uses the base le all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMap.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMap.lean#L7-L16

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_8a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation

theorem GlobalTheory.Henselisation.EtNbhd.base_le_all {R : Type} [CommRing R] [IsLocalRing R] (i : EtNbhd R) :
    EtNbhd.base ≤ i := by sorry
