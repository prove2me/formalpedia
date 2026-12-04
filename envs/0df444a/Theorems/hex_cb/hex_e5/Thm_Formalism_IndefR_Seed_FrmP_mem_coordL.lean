-- Prove2me | Theorems.hex_cb.hex_e5.Thm_Formalism_IndefR_Seed_FrmP_mem_coordL
-- name    : Formalism.IndefR.Seed.FrmP.mem_coordL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:40:55.700295+00:00
-- url     : https://prove2.me/theorems/cbe56e27-0ad1-560a-a8f7-c51e8abeafeb
-- title:
--   Frm P: mem coord L
-- statement:
--   The Frm P construction uses the mem coord L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L23-L26

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Seed.FrmP.mem_coordL (V : HSp D) (x : Fin V.rank → D.host.E) : x ∈ coordL V ↔ x ∈ Formalism.MainNotions.StandardLattice.L0c D V := by sorry
