-- Prove2me | Theorems.hex_84.hex_7c.Thm_P2M_Formalism_L2_PT_convOf___b874874ede61
-- name    : P2M_Formalism_L2_PT_convOf___b874874ede61
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:10.197285+00:00
-- url     : https://prove2.me/theorems/847cc97e-ee16-587b-aa56-459abdffa517
-- title:
--   P2 M Formalism L2 PT conv Of   b874874ede61: P2 M Formalism L2 PT conv Of   b874874ede61
-- statement:
--   The P2 M Formalism L2 PT conv Of   b874874ede61 construction uses the P2 M Formalism L2 PT conv Of   b874874ede61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L113-L115

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}

theorem P2M_Formalism_L2_PT_convOf___b874874ede61 (T : Formalism.L2.NormalizedTypesCompatibility D jE) (k : Fin 2) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    (convOf T k).ι = D.ntypes.teichC k := by sorry

alias «Formalism».«L2».«PT».«convOf_ι» := P2M_Formalism_L2_PT_convOf___b874874ede61
