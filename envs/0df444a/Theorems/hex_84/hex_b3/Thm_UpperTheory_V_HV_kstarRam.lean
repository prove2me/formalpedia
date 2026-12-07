-- Prove2me | Theorems.hex_84.hex_b3.Thm_UpperTheory_V_HV_kstarRam
-- name    : UpperTheory.V.HV.kstarRam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:06.090801+00:00
-- url     : https://prove2.me/theorems/84b3db5e-2402-5b60-b771-9b4df174a00b
-- title:
--   HV: kstar Ram
-- statement:
--   The HV construction uses the kstar Ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/KstarRam.lean#L23-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/KstarRam.lean#L23-L76

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_b5.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.kstarRam :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra (Kstar p) Ω] (A : ValuationSubring Ω), A.valuation (p : Ω) < 1 →
      ¬ Ine (F := ℚ) A ≤ galOf ℚ (Kstar p) Ω := by sorry
