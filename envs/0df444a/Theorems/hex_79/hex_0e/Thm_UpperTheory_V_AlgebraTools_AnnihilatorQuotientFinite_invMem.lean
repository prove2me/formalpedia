-- Prove2me | Theorems.hex_79.hex_0e.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_invMem
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.invMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:55.723413+00:00
-- url     : https://prove2.me/theorems/790ec86f-1aeb-5c61-8466-ea93df6b58ad
-- title:
--   Annihilator Quotient Finite: inv Mem
-- statement:
--   The Annihilator Quotient Finite construction uses the inv Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/InvMem.lean#L5-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/InvMem.lean#L5-L42

import Mathlib
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_InvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.invMem :
    ∀ (Λ M : Type) [CommRing Λ] [AddCommGroup M] [Module Λ M] [Module.Finite Λ M] (S : Subalgebra Λ (Module.End Λ M)) (u : (Module.End Λ M)ˣ), (u : Module.End Λ M) ∈ S → ((u⁻¹ : (Module.End Λ M)ˣ) : Module.End Λ M) ∈ S := by sorry
