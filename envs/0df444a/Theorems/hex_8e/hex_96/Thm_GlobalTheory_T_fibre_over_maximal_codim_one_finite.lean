-- Prove2me | Theorems.hex_8e.hex_96.Thm_GlobalTheory_T_fibre_over_maximal_codim_one_finite
-- name    : GlobalTheory.T.fibre_over_maximal_codim_one_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:07:01.133467+00:00
-- url     : https://prove2.me/theorems/8e965739-89dd-55c0-a637-d551f1ec04ef
-- title:
--   T: fibre over maximal codim one finite
-- statement:
--   The T construction uses the fibre over maximal codim one finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFiniteStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFiniteStatement.lean#L8-L12

import Mathlib
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFiniteStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fibre_over_maximal_codim_one_finite : ∀ (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X] [Ring.DimensionLEOne Γ(X, ⊤)] (P : Ideal Γ(X, ⊤))
    (t : Γ(X, ⊤)), P.IsMaximal → t ∈ P → t ≠ 0 →
      {z : X | GlobalTheory.SteinFibre.under z = P ∧ Order.coheight z = 1}.Finite ∧
      ∀ x : X, GlobalTheory.SteinFibre.under x = P → ∃ z : X, GlobalTheory.SteinFibre.under z = P ∧ Order.coheight z = 1 ∧ z ⤳ x := by sorry
