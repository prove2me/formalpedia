-- Prove2me | Theorems.hex_81.hex_dd.Thm_Formalism_IndefR_PHeisFC_finCovol
-- name    : Formalism.IndefR.PHeisFC.finCovol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:55:58.55241+00:00
-- url     : https://prove2.me/theorems/81ddfae5-9520-50ff-b82d-37afb543c473
-- title:
--   PHeis FC: fin Covol
-- statement:
--   The PHeis FC construction uses the fin Covol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L160-L167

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

theorem Formalism.IndefR.PHeisFC.finCovol {D : D7} (V W : HSp D) : Formalism.IndefR.Heis.FinCovol V W := by sorry
