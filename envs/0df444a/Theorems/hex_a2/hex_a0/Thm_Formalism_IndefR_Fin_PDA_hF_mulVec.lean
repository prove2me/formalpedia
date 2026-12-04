-- Prove2me | Theorems.hex_a2.hex_a0.Thm_Formalism_IndefR_Fin_PDA_hF_mulVec
-- name    : Formalism.IndefR.Fin.PDA.hF_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:11:10.333405+00:00
-- url     : https://prove2.me/theorems/a2a0b05d-c0b7-5ac3-8b8c-73acecfcb56d
-- title:
--   PDA: h F mul Vec
-- statement:
--   The PDA construction uses the h F mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/GlobalDualOfBasis.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/GlobalDualOfBasis.lean#L128-L132

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_7c.hex_ab.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDualOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.PDA.hF_mulVec (S T : HSp D) (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (s : Fin S.rank → D.host.E)
    (t : Fin T.rank → D.host.E) :
    ∑ cc, ∑ d, star (t cc) * T.gram cc d * ∑ a, γ d a * s a = hF T t (γ.mulVec s) := by sorry
