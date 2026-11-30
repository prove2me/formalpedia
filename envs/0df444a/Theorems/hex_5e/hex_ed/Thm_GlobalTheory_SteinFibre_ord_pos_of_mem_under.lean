-- Prove2me | Theorems.hex_5e.hex_ed.Thm_GlobalTheory_SteinFibre_ord_pos_of_mem_under
-- name    : GlobalTheory.SteinFibre.ord_pos_of_mem_under
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:45.748396+00:00
-- url     : https://prove2.me/theorems/5eed6b93-0c56-4ca5-8d0b-6749c9a7584f
-- title:
--   Stein Fibre: ord pos of mem under
-- statement:
--   The Stein Fibre construction uses the ord pos of mem under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderPositiveAlongFibre.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderPositiveAlongFibre.lean#L9-L37

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibre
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

theorem GlobalTheory.SteinFibre.ord_pos_of_mem_under (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    (t : Γ(X, ⊤)) (ht : t ∈ under z) (h0 : t ≠ 0) (hz : Order.coheight z = 1) :
    0 < Scheme.ord (algebraMap Γ(X, ⊤) X.functionField t) z := by sorry
