-- Prove2me | Theorems.hex_8c.hex_68.Thm_Formalism_L2_KerInert_pSerIota
-- name    : Formalism.L2.KerInert.pSerIota
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:35:25.162707+00:00
-- url     : https://prove2.me/theorems/8c682190-c96b-562c-b218-701364562822
-- title:
--   Ker Inert: p Ser Iota
-- statement:
--   The Ker Inert construction uses the p Ser Iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PowerSeriesEmbedding.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PowerSeriesEmbedding.lean#L39-L39

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_df.hex_16.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlaceB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions

theorem Formalism.L2.KerInert.pSerIota : PSerIota := by sorry
