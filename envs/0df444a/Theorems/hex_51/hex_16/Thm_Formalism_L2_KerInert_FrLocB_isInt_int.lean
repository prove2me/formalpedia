-- Prove2me | Theorems.hex_51.hex_16.Thm_Formalism_L2_KerInert_FrLocB_isInt_int
-- name    : Formalism.L2.KerInert.FrLocB.isInt_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:24:28.860486+00:00
-- url     : https://prove2.me/theorems/51161540-b189-525d-ace7-315316b36583
-- title:
--   Fr Loc B: is Int int
-- statement:
--   The Fr Loc B construction uses the is Int int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L188-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L188-L189

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)

theorem Formalism.L2.KerInert.FrLocB.isInt_int (t : ℤ) : IsIntegral ℤ (t : K) := by sorry
