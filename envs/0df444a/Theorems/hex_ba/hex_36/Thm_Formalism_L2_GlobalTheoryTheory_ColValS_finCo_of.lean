-- Prove2me | Theorems.hex_ba.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_finCo_of
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.finCo_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:38:52.233687+00:00
-- url     : https://prove2.me/theorems/ba3657d0-9691-5581-ae99-d1c06c944827
-- title:
--   Col Val S: fin Co of
-- statement:
--   The Col Val S construction uses the fin Co of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L160-L174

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
variable {u : D.what₂.Word} (B : ColBase D u)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.finCo_of (T : ∀ u : D.what₂.Word, Formalism.L2.Forms.Forms0 D u) (u : D.what₂.Word) (B : ColBase D u)
    (hB : B.rho = rhoC D) : FinCo (T u) B := by sorry
