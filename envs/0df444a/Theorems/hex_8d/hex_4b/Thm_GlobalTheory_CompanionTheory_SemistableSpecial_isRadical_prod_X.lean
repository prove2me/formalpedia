-- Prove2me | Theorems.hex_8d.hex_4b.Thm_GlobalTheory_CompanionTheory_SemistableSpecial_isRadical_prod_X
-- name    : GlobalTheory.CompanionTheory.SemistableSpecial.isRadical_prod_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:31.622903+00:00
-- url     : https://prove2.me/theorems/8d4b01bc-849c-42c4-8f41-e2421be3c150
-- title:
--   Semistable Special: is Radical prod X
-- statement:
--   The Semistable Special construction uses the is Radical prod X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibreProperty.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibreProperty.lean#L7-L32

import Mathlib
import Definitions.hex_4c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibreProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemistableSpecial
open MvPolynomial

theorem GlobalTheory.CompanionTheory.SemistableSpecial.isRadical_prod_X {k σ : Type} [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]
    (s : Finset σ) : IsRadical (∏ i ∈ s, (X i : MvPolynomial σ k)) := by sorry
