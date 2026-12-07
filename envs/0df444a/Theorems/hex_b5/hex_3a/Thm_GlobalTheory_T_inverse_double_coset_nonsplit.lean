-- Prove2me | Theorems.hex_b5.hex_3a.Thm_GlobalTheory_T_inverse_double_coset_nonsplit
-- name    : GlobalTheory.T.inverse_double_coset_nonsplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:14.702171+00:00
-- url     : https://prove2.me/theorems/b53ab833-bef8-54a0-b695-a57fcdc336b1
-- title:
--   T: inverse double coset nonsplit
-- statement:
--   The T construction uses the inverse double coset nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseDoubleCosetNonsplitStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseDoubleCosetNonsplitStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bd.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplit
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplitStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inverse_double_coset_nonsplit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (n : ℕ) (g : UL n w), ∃ k₁ ∈ KL n w, ∃ k₂ ∈ KL n w, g⁻¹ = k₁ * g * k₂ := by sorry
