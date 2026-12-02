-- Prove2me | Theorems.hex_d7.hex_d7.Thm_Formalism_IndefR_Fin_SelfDualLatticeFinitePlaces_hT_crd
-- name    : Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.hT_crd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:09:22.627079+00:00
-- url     : https://prove2.me/theorems/d7d776a1-aa24-59de-8a6b-d86136d1f06b
-- title:
--   Self Dual Lattice Finite Places: h T crd
-- statement:
--   The Self Dual Lattice Finite Places construction uses the h T crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L24-L31

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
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
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.hT_crd (V : HSp D) (x y : Fin V.rank → D.host.E) :
    V.hT (crd V x) (crd V y) = ∑ i, ∑ j, star (x i) * V.gram i j * y j := by sorry
