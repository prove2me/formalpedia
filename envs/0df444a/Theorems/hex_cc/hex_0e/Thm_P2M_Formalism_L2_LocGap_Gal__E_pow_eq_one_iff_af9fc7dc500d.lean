-- Prove2me | Theorems.hex_cc.hex_0e.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d
-- name    : P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:16:25.083137+00:00
-- url     : https://prove2.me/theorems/cc0e638e-0884-5346-a6f8-141088813c8d
-- title:
--   P2 M Formalism L2 Loc Gap Gal  E pow eq one iff af9fc7dc500d: P2 M Formalism L2 Loc Gap Gal  E pow eq one iff af9fc7dc500d
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  E pow eq one iff af9fc7dc500d construction uses the P2 M Formalism L2 Loc Gap Gal  E pow eq one iff af9fc7dc500d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L50-L61

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d (K : FinExt l) (i : ℕ) :
    σE K ^ i = 1 ↔ Module.finrank ℚ_[l] ↥(K0 K) ∣ i := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σE_pow_eq_one_iff» := P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d
