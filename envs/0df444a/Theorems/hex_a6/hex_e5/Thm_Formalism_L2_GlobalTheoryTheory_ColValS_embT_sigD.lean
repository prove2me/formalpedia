-- Prove2me | Theorems.hex_a6.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_embT_sigD
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.embT_sigD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:32:31.824382+00:00
-- url     : https://prove2.me/theorems/a6e5d6f0-8f5b-55e1-b94d-427aa25d4c33
-- title:
--   Col Val S: emb T sig D
-- statement:
--   The Col Val S construction uses the emb T sig D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L16-L20

import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_17.hex_fa.Def_Formalism_LocalToGlobal_GlobalTheory_TransposeBaseMatrixInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.embT_sigD (τ : D.what₂.Tau) (a : D.host.E) :
    Formalism.L2.Forms.embT D τ (Formalism.L2.Forms.sigD D a) = starRingEnd ℂ (Formalism.L2.Forms.embT D τ a) := by sorry
