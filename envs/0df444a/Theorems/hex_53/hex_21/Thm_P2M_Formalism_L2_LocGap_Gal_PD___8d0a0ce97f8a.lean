-- Prove2me | Theorems.hex_53.hex_21.Thm_P2M_Formalism_L2_LocGap_Gal_PD___8d0a0ce97f8a
-- name    : P2M_Formalism_L2_LocGap_Gal_PD___8d0a0ce97f8a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:54:30.690856+00:00
-- url     : https://prove2.me/theorems/53210d4a-0f2a-426f-9fa0-f68c8971f48a
-- title:
--   P2 M Formalism L2 Loc Gap Gal PD   8d0a0ce97f8a: P2 M Formalism L2 Loc Gap Gal PD   8d0a0ce97f8a
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal PD   8d0a0ce97f8a construction uses the P2 M Formalism L2 Loc Gap Gal PD   8d0a0ce97f8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L45-L48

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

theorem P2M_Formalism_L2_LocGap_Gal_PD___8d0a0ce97f8a (K : FinExt l) (x : ↥(K0 K)) (hx : ‖((x : ↥(K0 K)) : Om l)‖ ≤ 1) :
    ‖(((σ K x : ↥(K0 K))) : Om l) - ((x : ↥(K0 K)) : Om l) ^ l‖ < 1 := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«PD_σ» := P2M_Formalism_L2_LocGap_Gal_PD___8d0a0ce97f8a
