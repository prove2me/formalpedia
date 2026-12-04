-- Prove2me | Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_PHeisFC_exU
-- name    : Formalism.IndefR.PHeisFC.exU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:20.609257+00:00
-- url     : https://prove2.me/theorems/9b5c7776-38c3-5c6a-b147-03414efd39c6
-- title:
--   PHeis FC: ex U
-- statement:
--   The PHeis FC construction uses the ex U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L67-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L67-L97

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}

theorem Formalism.IndefR.PHeisFC.exU (V W : HSp D) (x : WA V W) : ∃! g : ratL V W, g +ᵥ x ∈ FD V W := by sorry
