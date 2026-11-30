-- Prove2me | Theorems.hex_6d.hex_19.Thm_UpperTheory_Ram_not_dvd_natAbs_discr
-- name    : UpperTheory.Ram.not_dvd_natAbs_discr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:56.153069+00:00
-- url     : https://prove2.me/theorems/6d19d407-e059-4d46-a103-478a33711646
-- title:
--   Ram: not dvd nat Abs discr
-- statement:
--   The Ram construction uses the not dvd nat Abs discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L64-L66

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.BasicNotions
open scoped Pointwise
open UpperTheory UpperTheory.Ram
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Ram.not_dvd_natAbs_discr {p : ℕ} (hp : p.Prime) (hs : p ∉ H.small) (hq : p ≠ H.q) (hd : p ≠ H.d) :
    ¬ p ∣ (discr H.E).natAbs := by sorry
