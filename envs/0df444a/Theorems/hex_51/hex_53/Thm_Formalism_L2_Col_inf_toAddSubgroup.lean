-- Prove2me | Theorems.hex_51.hex_53.Thm_Formalism_L2_Col_inf_toAddSubgroup
-- name    : Formalism.L2.Col.inf_toAddSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:36.67521+00:00
-- url     : https://prove2.me/theorems/515342b6-e98b-52c4-8498-ef3e4c176e1b
-- title:
--   Col: inf to Add Subgroup
-- statement:
--   The Col construction uses the inf to Add Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L274-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L274-L275

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.inf_toAddSubgroup {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (p q : Submodule R V) :
    (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup := by sorry
