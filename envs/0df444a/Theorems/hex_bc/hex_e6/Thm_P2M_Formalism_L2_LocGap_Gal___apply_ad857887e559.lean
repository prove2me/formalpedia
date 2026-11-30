-- Prove2me | Theorems.hex_bc.hex_e6.Thm_P2M_Formalism_L2_LocGap_Gal___apply_ad857887e559
-- name    : P2M_Formalism_L2_LocGap_Gal___apply_ad857887e559
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:24.614843+00:00
-- url     : https://prove2.me/theorems/bce6b505-51e7-56da-998c-c36334db21e7
-- title:
--   P2 M Formalism L2 Loc Gap Gal   apply ad857887e559: P2 M Formalism L2 Loc Gap Gal   apply ad857887e559
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal   apply ad857887e559 construction uses the P2 M Formalism L2 Loc Gap Gal   apply ad857887e559 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L30-L30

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

theorem P2M_Formalism_L2_LocGap_Gal___apply_ad857887e559 (K : FinExt l) (x : ↥(K0 K)) : σ K x = σE K x := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σ_apply» := P2M_Formalism_L2_LocGap_Gal___apply_ad857887e559
