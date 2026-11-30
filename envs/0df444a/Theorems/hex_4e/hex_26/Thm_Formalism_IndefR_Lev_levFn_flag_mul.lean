-- Prove2me | Theorems.hex_4e.hex_26.Thm_Formalism_IndefR_Lev_levFn_flag_mul
-- name    : Formalism.IndefR.Lev.levFn_flag_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:12:47.31463+00:00
-- url     : https://prove2.me/theorems/4e263823-ba30-5d61-863e-aebd0841386f
-- title:
--   Lev: lev Fn flag mul
-- statement:
--   The Lev construction uses the lev Fn flag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SubgroupCharExtensionOneApply.lean#L193-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SubgroupCharExtensionOneApply.lean#L193-L207

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}

theorem Formalism.IndefR.Lev.levFn_flag_mul {x y : GL (Fin V.rank) (EAf D)} (hx : x ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L)
    (hy : y ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L) :
    Formalism.L2.DIV.levFn β (flagL L) (x * y) = Formalism.L2.DIV.levFn β (flagL L) x * Formalism.L2.DIV.levFn β (flagL L) y := by sorry
