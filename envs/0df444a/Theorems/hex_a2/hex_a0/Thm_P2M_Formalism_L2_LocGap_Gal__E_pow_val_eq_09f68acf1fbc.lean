-- Prove2me | Theorems.hex_a2.hex_a0.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_val_eq_09f68acf1fbc
-- name    : P2M_Formalism_L2_LocGap_Gal__E_pow_val_eq_09f68acf1fbc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:17:47.553986+00:00
-- url     : https://prove2.me/theorems/a2a00147-1384-45ce-ad1a-7fa87eebf0bf
-- title:
--   P2 M Formalism L2 Loc Gap Gal  E pow val eq 09f68acf1fbc: P2 M Formalism L2 Loc Gap Gal  E pow val eq 09f68acf1fbc
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  E pow val eq 09f68acf1fbc construction uses the P2 M Formalism L2 Loc Gap Gal  E pow val eq 09f68acf1fbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L102-L105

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

theorem P2M_Formalism_L2_LocGap_Gal__E_pow_val_eq_09f68acf1fbc {K : FinExt l} {a b : ℕ}
    (h : (a : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) = (b : ZMod _)) : σE K ^ a = σE K ^ b := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σE_pow_val_eq» := P2M_Formalism_L2_LocGap_Gal__E_pow_val_eq_09f68acf1fbc
