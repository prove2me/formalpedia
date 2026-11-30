-- Prove2me | Theorems.hex_56.hex_8f.Thm_GlobalTheory_Henselisation_Hens_exists_of
-- name    : GlobalTheory.Henselisation.Hens.exists_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:16.341327+00:00
-- url     : https://prove2.me/theorems/568fb320-e0e3-587e-bbb1-349aa49fdabb
-- title:
--   Hens: exists of
-- statement:
--   The Hens construction uses the exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHens.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHens.lean#L20-L24

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_8d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhoodStatement
import Definitions.hex_8c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.Henselisation.Hens.exists_of (hdir : IsDirected (EtNbhd R) (· ≤ ·)) (z : Hens R) :
    ∃ (i : EtNbhd R) (y : i.B), Hens.of i y = z := by sorry
