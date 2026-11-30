-- Prove2me | Theorems.hex_6c.hex_8e.Thm_P2M_Formalism_L2_LocGap_Gal___bij_2867027f504e
-- name    : P2M_Formalism_L2_LocGap_Gal___bij_2867027f504e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:30.621052+00:00
-- url     : https://prove2.me/theorems/6c8ee412-4b21-5d20-bf0f-199bf8c1f383
-- title:
--   P2 M Formalism L2 Loc Gap Gal   bij 2867027f504e: P2 M Formalism L2 Loc Gap Gal   bij 2867027f504e
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal   bij 2867027f504e construction uses the P2 M Formalism L2 Loc Gap Gal   bij 2867027f504e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L32-L32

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

theorem P2M_Formalism_L2_LocGap_Gal___bij_2867027f504e (K : FinExt l) : Function.Bijective (σ K) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σ_bij» := P2M_Formalism_L2_LocGap_Gal___bij_2867027f504e
