-- Prove2me | Theorems.hex_7b.hex_6e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_X__93544007ea25
-- name    : P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_X__93544007ea25
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:02.589493+00:00
-- url     : https://prove2.me/theorems/7b6ece39-9a8b-5b65-8144-7c24c1229687
-- title:
--   P2 M Formalism Main Notions Formal Group System Pf ne X  93544007ea25: P2 M Formalism Main Notions Formal Group System Pf ne X  93544007ea25
-- statement:
--   The P2 M Formalism Main Notions Formal Group System Pf ne X  93544007ea25 construction uses the P2 M Formalism Main Notions Formal Group System Pf ne X  93544007ea25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L55-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L55-L85

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_X__93544007ea25 (hS : Formalism.MainNotions.SizesAt L) (hk : D.R.k ≤ Formalism.MainNotions.G.rG L.sc) : L.sc.X' ≤ ne_CX := by sorry

alias «Formalism».«MainNotions».«FormalGroupSystem».«Pf».«ne_X'» := P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_X__93544007ea25
