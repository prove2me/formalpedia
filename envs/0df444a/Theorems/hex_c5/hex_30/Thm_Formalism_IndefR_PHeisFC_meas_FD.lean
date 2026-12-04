-- Prove2me | Theorems.hex_c5.hex_30.Thm_Formalism_IndefR_PHeisFC_meas_FD
-- name    : Formalism.IndefR.PHeisFC.meas_FD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:20.561177+00:00
-- url     : https://prove2.me/theorems/c53072b4-2a17-5ea2-a69d-c469d6f5b59a
-- title:
--   PHeis FC: meas FD
-- statement:
--   The PHeis FC construction uses the meas FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L102-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L102-L120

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
open scoped Classical

theorem Formalism.IndefR.PHeisFC.meas_FD (V W : HSp D) : MeasurableSet (FD V W) := by sorry
