-- Prove2me | Theorems.hex_4e.hex_8b.Thm_UpperTheory_V_Stick_red
-- name    : UpperTheory.V.Stick.red
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:30.441531+00:00
-- url     : https://prove2.me/theorems/4e8b62ed-bda8-48f0-81c0-f36a54f1fd25
-- title:
--   Stick: red
-- statement:
--   The Stick construction uses the red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/ImportsBis.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/ImportsBis.lean#L6-L35

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors

theorem UpperTheory.V.Stick.red :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)),
    (Ideal.absNorm P = p → ∃ π : 𝓞 K →+* ZMod p, RingHom.ker π = P) ∧
    ∀ π : 𝓞 K →+* ZMod p, RingHom.ker π = P → Ideal.absNorm P = p ∧ P.IsMaximal ∧ Prime P ∧ (p : 𝓞 K) ∈ P := by sorry
