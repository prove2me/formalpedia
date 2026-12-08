-- Prove2me | Theorems.hex_69.hex_7f.Thm_GlobalTheory_T_exists_norm_of_conjFixed_unit_tamePlace
-- name    : GlobalTheory.T.exists_norm_of_conjFixed_unit_tamePlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:46:21.415914+00:00
-- url     : https://prove2.me/theorems/697f8e02-1f54-532f-bf0f-77c5d525cc78
-- title:
--   T: exists norm of conj Fixed unit tame Place
-- statement:
--   The T construction uses the exists norm of conj Fixed unit tame Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOfConjFixedUnitTamePlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOfConjFixedUnitTamePlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOfConjFixedUnitTamePlace
import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_69.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOfConjFixedUnitTamePlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_norm_of_conjFixed_unit_tamePlace : ∀ (D : D7) (v : Pl D) (ε : AE D), Tame D v → ε * ε = ε → cA D ε = ε → ε ∈ intAt D (· = v) → (∀ a, a ∈ idAt D (· = v) ↔ ε * a = a) → ∀ u ∈ intAt D (· = v), cA D u = u → (∃ y ∈ intAt D (· = v), u * y = ε) → ∃ x ∈ intAt D (· = v), x * cA D x = u := by sorry
