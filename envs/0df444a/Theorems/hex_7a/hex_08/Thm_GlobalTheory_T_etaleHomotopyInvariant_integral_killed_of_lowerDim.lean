-- Prove2me | Theorems.hex_7a.hex_08.Thm_GlobalTheory_T_etaleHomotopyInvariant_integral_killed_of_lowerDim
-- name    : GlobalTheory.T.etaleHomotopyInvariant_integral_killed_of_lowerDim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:05:31.158095+00:00
-- url     : https://prove2.me/theorems/7a08ff37-bce2-5721-a992-53edaf91e579
-- title:
--   T: etale Homotopy Invariant integral killed of lower Dim
-- statement:
--   The T construction uses the etale Homotopy Invariant integral killed of lower Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantIntegralKilledOfLowerDimStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantIntegralKilledOfLowerDimStatement.lean#L10-L11

import Mathlib
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantIntegralKilledOfLowerDim
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_b6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnionStatement
import Definitions.hex_2d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantIntegralKilledOfLowerDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleHomotopyInvariant_integral_killed_of_lowerDim : ∀ (q : ℕ) [NeZero q] (d : ℕ), (∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R], IsUnit (q : R) → ringKrullDim R < d → HInv q R) → ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra.FiniteType ℤ D], IsUnit (q : D) → ringKrullDim D ≤ d → ∀ (E : Type) [CommRing E] [Algebra D E] [Algebra.IsIntegral D E] (s : D), s ≠ 0 → algebraMap D E s = 0 → HInv q E := by sorry
