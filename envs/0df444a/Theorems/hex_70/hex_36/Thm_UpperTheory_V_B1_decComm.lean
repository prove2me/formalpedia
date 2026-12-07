-- Prove2me | Theorems.hex_70.hex_36.Thm_UpperTheory_V_B1_decComm
-- name    : UpperTheory.V.B1.decComm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:07.011925+00:00
-- url     : https://prove2.me/theorems/703667d8-5a1c-50b6-b9b9-9bc4eb9420bf
-- title:
--   B1: dec Comm
-- statement:
--   The B1 construction uses the dec Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/DecComm.lean#L32-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/DecComm.lean#L32-L112

import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
import Definitions.hex_7b.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_DecComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.B1

theorem UpperTheory.V.B1.decComm :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (p : ℕ) [Fact p.Prime] (B : ValuationSubring Ω), B.valuation (p : Ω) < 1 →
    ⁅Dec (F := F) B, Dec (F := F) B⁆ ≤ Ine (F := F) B := by sorry
