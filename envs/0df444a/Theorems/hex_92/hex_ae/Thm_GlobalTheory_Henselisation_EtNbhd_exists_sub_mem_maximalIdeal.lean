-- Prove2me | Theorems.hex_92.hex_ae.Thm_GlobalTheory_Henselisation_EtNbhd_exists_sub_mem_maximalIdeal
-- name    : GlobalTheory.Henselisation.EtNbhd.exists_sub_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:41.855436+00:00
-- url     : https://prove2.me/theorems/92ae4c44-c5ca-5176-99fc-7766e9bbb9bc
-- title:
--   Et Nbhd: exists sub mem maximal Ideal
-- statement:
--   The Et Nbhd construction uses the exists sub mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealPointedEtaleNeighbourhoo.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealPointedEtaleNeighbourhoo.lean#L7-L37

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_7e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhoo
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

theorem GlobalTheory.Henselisation.EtNbhd.exists_sub_mem_maximalIdeal :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (b : i.B),
      ∃ r : R, b - algebraMap R i.B r ∈ maximalIdeal i.B := by sorry
