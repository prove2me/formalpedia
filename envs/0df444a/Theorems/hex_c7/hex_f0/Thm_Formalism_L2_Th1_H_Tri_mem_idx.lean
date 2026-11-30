-- Prove2me | Theorems.hex_c7.hex_f0.Thm_Formalism_L2_Th1_H_Tri_mem_idx
-- name    : Formalism.L2.Th1.H.Tri.mem_idx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:34.299956+00:00
-- url     : https://prove2.me/theorems/c7f081ec-3a5a-491c-956d-6949f67a624b
-- title:
--   Tri: mem idx
-- statement:
--   The Tri construction uses the mem idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean#L68-L71

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.Tri.mem_idx {Λ₁ : AddSubgroup V} {S₂ S₃ : Finset V} {p : V × V} :
    p ∈ idx Λ₁ S₂ S₃ ↔ p.1 ∈ S₃ ∧ p.2 ∈ S₂ ∧ p.1 + p.2 ∈ Λ₁ := by sorry
