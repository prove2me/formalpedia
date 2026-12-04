-- Prove2me | Theorems.hex_ca.hex_ef.Thm_Formalism_MainNotions_Inhab_typePrime_facts
-- name    : Formalism.MainNotions.Inhab.typePrime_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:47:28.850374+00:00
-- url     : https://prove2.me/theorems/caef8464-e0e5-579d-9f0a-b74c14b870c1
-- title:
--   Inhab: type Prime facts
-- statement:
--   The Inhab construction uses the type Prime facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L24-L44

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField

theorem Formalism.MainNotions.Inhab.typePrime_facts {q d g : ℕ} (hq : q.Prime) (hd : d.Prime) (hq2 : Odd q) (hd2 : Odd d) (h1 : 1 < g)
    (hg : g ≡ 1 [MOD 16 * q * d]) :
    g ≠ 2 ∧ g ≠ q ∧ g ≠ d ∧ jacobiSym (-(q : ℤ)) g = 1 ∧ jacobiSym (-(d : ℤ)) g = 1 ∧
      (g : ZMod (2 ^ (2 + 2))) = 1 := by sorry
