-- Prove2me | Theorems.hex_d6.hex_cf.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_altE_add_right
-- name    : Formalism.L2.Th1.H.CharacterSumTripleLemmas.altE_add_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:01.653595+00:00
-- url     : https://prove2.me/theorems/d6cf4de7-1aec-59bc-9244-40ad5134116a
-- title:
--   Character Sum Triple Lemmas: alt E add right
-- statement:
--   The Character Sum Triple Lemmas construction uses the alt E add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L113-L114

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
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
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.CharacterSumTripleLemmas.altE_add_right (H : Sesq V) (x y y' : V) : altE H x (y + y') = altE H x y + altE H x y' := by sorry
