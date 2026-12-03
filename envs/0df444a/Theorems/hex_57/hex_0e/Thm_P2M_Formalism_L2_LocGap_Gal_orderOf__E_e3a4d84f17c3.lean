-- Prove2me | Theorems.hex_57.hex_0e.Thm_P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3
-- name    : P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:09.382271+00:00
-- url     : https://prove2.me/theorems/570ea0f7-9e53-400a-bc98-9ee177ca8f30
-- title:
--   P2 M Formalism L2 Loc Gap Gal order Of  E e3a4d84f17c3: P2 M Formalism L2 Loc Gap Gal order Of  E e3a4d84f17c3
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal order Of  E e3a4d84f17c3 construction uses the P2 M Formalism L2 Loc Gap Gal order Of  E e3a4d84f17c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L63-L66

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

theorem P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3 (K : FinExt l) : orderOf (σE K) = Module.finrank ℚ_[l] ↥(K0 K) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«orderOf_σE» := P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3
