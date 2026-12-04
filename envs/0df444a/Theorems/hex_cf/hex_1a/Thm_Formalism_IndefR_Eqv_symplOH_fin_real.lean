-- Prove2me | Theorems.hex_cf.hex_1a.Thm_Formalism_IndefR_Eqv_symplOH_fin_real
-- name    : Formalism.IndefR.Eqv.symplOH_fin_real
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:36.90972+00:00
-- url     : https://prove2.me/theorems/cf1a3308-613f-5436-abda-daa4c4b65e76
-- title:
--   Eqv: sympl OH fin real
-- statement:
--   The Eqv construction uses the sympl OH fin real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHSmulRight.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHSmulRight.lean#L63-L66

import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}

theorem Formalism.IndefR.Eqv.symplOH_fin_real (u y : WO S T) (hu : eFin D • u = u) (hy : eInf D • y = y) : symplOH S T u y = 0 := by sorry
