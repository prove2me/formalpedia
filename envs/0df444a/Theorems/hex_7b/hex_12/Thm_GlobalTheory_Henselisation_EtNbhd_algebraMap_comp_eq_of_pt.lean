-- Prove2me | Theorems.hex_7b.hex_12.Thm_GlobalTheory_Henselisation_EtNbhd_algebraMap_comp_eq_of_pt
-- name    : GlobalTheory.Henselisation.EtNbhd.algebraMap_comp_eq_of_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:13.07623+00:00
-- url     : https://prove2.me/theorems/7b126898-e485-51ab-8625-329365d51d13
-- title:
--   Et Nbhd: algebra Map comp eq of pt
-- statement:
--   The Et Nbhd construction uses the algebra Map comp eq of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L11-L24

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_dc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation GlobalTheory.Henselisation.EtNbhd
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.Henselisation.EtNbhd.algebraMap_comp_eq_of_pt {i j : EtNbhd R} (φ₁ φ₂ : i.A →ₐ[R] j.A)
    (h₁ : j.pt.comp φ₁ = i.pt) (h₂ : j.pt.comp φ₂ = i.pt) (a : i.A) :
    algebraMap j.A j.B (φ₁ a) = algebraMap j.A j.B (φ₂ a) := by sorry
