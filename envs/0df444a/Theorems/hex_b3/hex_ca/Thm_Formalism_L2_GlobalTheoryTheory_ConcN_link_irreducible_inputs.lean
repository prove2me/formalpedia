-- Prove2me | Theorems.hex_b3.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_inputs
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_inputs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:00:29.087553+00:00
-- url     : https://prove2.me/theorems/b3ca2f2a-ab98-5b2e-b99c-01584f633f9f
-- title:
--   Conc N: link irreducible inputs
-- statement:
--   The Conc N construction uses the link irreducible inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L467-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L467-L473

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_inputs : LinkIrreducibleInputs := by sorry
