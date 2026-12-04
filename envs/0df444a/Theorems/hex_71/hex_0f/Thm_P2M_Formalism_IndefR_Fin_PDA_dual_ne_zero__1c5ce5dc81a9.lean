-- Prove2me | Theorems.hex_71.hex_0f.Thm_P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9
-- name    : P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:11.621366+00:00
-- url     : https://prove2.me/theorems/710f8375-9637-5c78-a015-97668803c21b
-- title:
--   P2 M Formalism Indef R Fin PDA dual ne zero  1c5ce5dc81a9: P2 M Formalism Indef R Fin PDA dual ne zero  1c5ce5dc81a9
-- statement:
--   The P2 M Formalism Indef R Fin PDA dual ne zero  1c5ce5dc81a9 construction uses the P2 M Formalism Indef R Fin PDA dual ne zero  1c5ce5dc81a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/GlobalDualOfBasis.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/GlobalDualOfBasis.lean#L32-L33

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

theorem P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 := by sorry

alias «Formalism».«IndefR».«Fin».«PDA».«dual_ne_zero'» := P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9
