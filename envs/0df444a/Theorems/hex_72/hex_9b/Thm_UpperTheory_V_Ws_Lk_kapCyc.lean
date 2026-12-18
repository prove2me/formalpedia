-- Prove2me | Theorems.hex_72.hex_9b.Thm_UpperTheory_V_Ws_Lk_kapCyc
-- name    : UpperTheory.V.Ws.Lk.kapCyc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:54:23.269274+00:00
-- url     : https://prove2.me/theorems/729b74cc-26f6-59fa-a64e-371c230d9d6e
-- title:
--   Lk: kap Cyc
-- statement:
--   The Lk construction uses the kap Cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/KapCyc.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/KapCyc.lean#L21-L52

import Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
import Definitions.hex_00.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_KapCyc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Ws.Lk

theorem UpperTheory.V.Ws.Lk.kapCyc :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c} {T : Tower D} (P : Pre T), D.Good → ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ (a b : ℤ) (k : ℕ), 0 < k ∧ Odd b ∧ ∀ g ∈ Ine (F := T.L) A, (P.κ g * cycBar T.L Ω l g ^ (-a)) ^ k = 1 ∧ (P.βL g ^ 2 * cycBar T.L Ω l g ^ (-b)) ^ k = 1 := by sorry
