-- Prove2me | Theorems.hex_a1.hex_30.Thm_UpperTheory_V_Stick_clRep_apply
-- name    : UpperTheory.V.Stick.clRep_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:21:52.308549+00:00
-- url     : https://prove2.me/theorems/a1304b1d-e813-5cdc-94a1-08b7e14914d7
-- title:
--   Stick: cl Rep apply
-- statement:
--   The Stick construction uses the cl Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L33-L34

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Stick
variable (K : Type) [Field K] [NumberField K]

theorem UpperTheory.V.Stick.clRep_apply (σ : Gal(K/ℚ)) (c : ClassGroup (𝓞 K)) :
    clRep K σ (Additive.ofMul c) = Additive.ofMul (clMap σ.toRingEquiv c) := by sorry
