-- Prove2me | Theorems.hex_cb.hex_4d.Thm_GlobalTheory_SteinFibre_genericPoint_mem_basicOpen
-- name    : GlobalTheory.SteinFibre.genericPoint_mem_basicOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:27:26.684591+00:00
-- url     : https://prove2.me/theorems/cb4d4b72-bd69-5aaf-8545-715e9eae4273
-- title:
--   Stein Fibre: generic Point mem basic Open
-- statement:
--   The Stein Fibre construction uses the generic Point mem basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L25-L32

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

theorem GlobalTheory.SteinFibre.genericPoint_mem_basicOpen {X : Scheme.{0}} [IsIntegral X] (t : Γ(X, ⊤)) (ht : t ≠ 0) :
    genericPoint X ∈ X.basicOpen t := by sorry
