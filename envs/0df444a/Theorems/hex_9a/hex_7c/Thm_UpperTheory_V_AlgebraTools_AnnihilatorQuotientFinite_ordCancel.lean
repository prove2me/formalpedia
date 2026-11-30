-- Prove2me | Theorems.hex_9a.hex_7c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordCancel
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordCancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:53.022088+00:00
-- url     : https://prove2.me/theorems/9a7ccec2-f721-5ee2-9d98-0512e1044fe6
-- title:
--   Annihilator Quotient Finite: ord Cancel
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L37-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L37-L65

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordCancel :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} {U e : Module.End R M}, IsOrdProj I U e → ∀ (J : Ideal R) (n : ℕ) (z : M), e z = z → (U ^ n) z ∈ (J • ⊤ : Submodule R M) → z ∈ (J • ⊤ : Submodule R M) := by sorry
