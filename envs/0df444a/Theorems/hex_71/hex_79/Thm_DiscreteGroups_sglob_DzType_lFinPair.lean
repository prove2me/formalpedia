-- Prove2me | Theorems.hex_71.hex_79.Thm_DiscreteGroups_sglob_DzType_lFinPair
-- name    : DiscreteGroups.sglob.DzType.lFinPair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:58.799274+00:00
-- url     : https://prove2.me/theorems/7179c83d-c608-5509-8541-1ddc1ebaae0a
-- title:
--   Dz Type: l Fin Pair
-- statement:
--   The Dz Type construction uses the l Fin Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFinPair.lean#L12-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFinPair.lean#L12-L68

import Mathlib
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_24.hex_c7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.lFinPair : LFinPair := by sorry
