-- Prove2me | Theorems.hex_76.hex_71.Thm_GlobalTheory_Henselisation_trans_system
-- name    : GlobalTheory.Henselisation.trans_system
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:28.614267+00:00
-- url     : https://prove2.me/theorems/7671cc54-4041-56a7-a21a-cedcd5e6b9fa
-- title:
--   Henselisation: trans system
-- statement:
--   The Henselisation construction uses the trans system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L37-L53

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_dc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystem
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl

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

theorem GlobalTheory.Henselisation.trans_system : ∀ (R : Type) [CommRing R] [IsLocalRing R], (∀ (i : EtNbhd R) (x : i.B), EtNbhd.trans (le_refl i) x = x) ∧ ∀ (i j k : EtNbhd R) (hij : i ≤ j) (hjk : j ≤ k) (x : i.B), EtNbhd.trans hjk (EtNbhd.trans hij x) = EtNbhd.trans (hij.trans hjk) x := by sorry
