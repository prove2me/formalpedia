-- Prove2me | Theorems.hex_cb.hex_b0.Thm_P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c
-- name    : P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:11.460979+00:00
-- url     : https://prove2.me/theorems/cbb0d682-473a-5190-baab-f6f86942d593
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Q cyc 8ab027618f2c: P2 M Formalism L2 Loc Gap Gal  Q cyc 8ab027618f2c
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Q cyc 8ab027618f2c construction uses the P2 M Formalism L2 Loc Gap Gal  Q cyc 8ab027618f2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L40-L47

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}

theorem P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c (g : GQ l) (m : ℕ) (ζ : Om l) (h : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χQ l g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«χQ_cyc» := P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c
