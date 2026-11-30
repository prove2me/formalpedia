-- Prove2me | Theorems.hex_5b.hex_de.Thm_GlobalTheory_Henselisation_Hens_of_algebraMap
-- name    : GlobalTheory.Henselisation.Hens.of_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:42.113518+00:00
-- url     : https://prove2.me/theorems/5bde7676-5f39-5bf8-bf0a-ed6fc4d39ec2
-- title:
--   Hens: of algebra Map
-- statement:
--   The Hens construction uses the of algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMap.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMap.lean#L18-L29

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

theorem GlobalTheory.Henselisation.Hens.of_algebraMap (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (r : R) :
    Hens.of i (algebraMap R i.B r) = algebraMap R (Hens R) r := by sorry
