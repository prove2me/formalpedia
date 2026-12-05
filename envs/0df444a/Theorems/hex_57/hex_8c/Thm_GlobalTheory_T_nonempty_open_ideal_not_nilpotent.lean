-- Prove2me | Theorems.hex_57.hex_8c.Thm_GlobalTheory_T_nonempty_open_ideal_not_nilpotent
-- name    : GlobalTheory.T.nonempty_open_ideal_not_nilpotent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:14:13.348471+00:00
-- url     : https://prove2.me/theorems/578c8fcb-b405-564b-a820-49fa9a1ff0a7
-- title:
--   T: nonempty open ideal not nilpotent
-- statement:
--   The T construction uses the nonempty open ideal not nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonemptyOpenIdealNotNilpotentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonemptyOpenIdealNotNilpotentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d6.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonemptyOpenIdealNotNilpotent
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_b9.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonemptyOpenIdealNotNilpotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_open_ideal_not_nilpotent : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) (W : J.subscheme.Opens), (W : Set J.subscheme).Nonempty → ∃ J₀ : X.IdealSheafData, (∀ (V : X.affineOpens) (f : Γ(X, V)), f ∈ J₀.ideal V → J.subschemeι ⁻¹ᵁ X.basicOpen f ≤ W) ∧ ∀ m, ¬ powIdeal J₀ m ≤ J := by sorry
