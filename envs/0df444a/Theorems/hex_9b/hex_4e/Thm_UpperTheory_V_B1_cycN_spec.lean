-- Prove2me | Theorems.hex_9b.hex_4e.Thm_UpperTheory_V_B1_cycN_spec
-- name    : UpperTheory.V.B1.cycN_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:23.495002+00:00
-- url     : https://prove2.me/theorems/9b4edb33-6180-5fef-880b-dd5ee01fb40e
-- title:
--   B1: cyc N spec
-- statement:
--   The B1 construction uses the cyc N spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/OnePrimeOfTop.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/OnePrimeOfTop.lean#L27-L37

import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open UpperTheory UpperTheory.V
open UpperTheory.V.B1
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (N : ℕ) [NeZero N]

theorem UpperTheory.V.B1.cycN_spec (g : G F Ω) {ζ : Ω} (h : ζ ^ N = 1) : g ζ = ζ ^ (cycN F Ω N g : ZMod N).val := by sorry
