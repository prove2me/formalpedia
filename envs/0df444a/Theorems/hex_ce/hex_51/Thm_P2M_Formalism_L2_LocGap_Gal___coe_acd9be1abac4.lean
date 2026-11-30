-- Prove2me | Theorems.hex_ce.hex_51.Thm_P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4
-- name    : P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:53:28.852486+00:00
-- url     : https://prove2.me/theorems/ce512dcd-e0ab-558d-b923-2b5e4d60749d
-- title:
--   P2 M Formalism L2 Loc Gap Gal   coe acd9be1abac4: P2 M Formalism L2 Loc Gap Gal   coe acd9be1abac4
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal   coe acd9be1abac4 construction uses the P2 M Formalism L2 Loc Gap Gal   coe acd9be1abac4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L41-L43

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

theorem P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4 (K : FinExt l) (x : ↥(K0 K)) : ((σ K x : ↥(K0 K)) : Om l) = FrobQ l (x : Om l) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σ_coe» := P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4
