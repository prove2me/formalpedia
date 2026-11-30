-- Prove2me | Theorems.hex_a8.hex_c0.Thm_GlobalTheory_SteinFibre_coheight_ne_zero_of_mem_under
-- name    : GlobalTheory.SteinFibre.coheight_ne_zero_of_mem_under
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:16:00.098963+00:00
-- url     : https://prove2.me/theorems/a8c0a3fb-342e-57cc-8bfb-d621489b2a52
-- title:
--   Stein Fibre: coheight ne zero of mem under
-- statement:
--   The Stein Fibre construction uses the coheight ne zero of mem under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L34-L42

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.coheight_ne_zero_of_mem_under {X : Scheme.{0}} [IsIntegral X] {t : Γ(X, ⊤)} (ht : t ≠ 0)
    {z : X} (hz : t ∈ under z) : Order.coheight z ≠ 0 := by sorry
