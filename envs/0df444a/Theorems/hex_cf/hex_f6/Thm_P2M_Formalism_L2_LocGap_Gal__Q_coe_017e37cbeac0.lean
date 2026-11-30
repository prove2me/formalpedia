-- Prove2me | Theorems.hex_cf.hex_f6.Thm_P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0
-- name    : P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:55:58.997799+00:00
-- url     : https://prove2.me/theorems/cff699e0-74c8-44cd-b27a-318dc7902cf2
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Q coe 017e37cbeac0: P2 M Formalism L2 Loc Gap Gal  Q coe 017e37cbeac0
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Q coe 017e37cbeac0 construction uses the P2 M Formalism L2 Loc Gap Gal  Q coe 017e37cbeac0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L23-L23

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

theorem P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0 (g : GQ l) : ((χQ l g : ℚ_[l]ˣ) : ℚ_[l]) = (((χZ l g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«χQ_coe» := P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0
