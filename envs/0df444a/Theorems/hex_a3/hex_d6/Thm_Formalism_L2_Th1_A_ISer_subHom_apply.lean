-- Prove2me | Theorems.hex_a3.hex_d6.Thm_Formalism_L2_Th1_A_ISer_subHom_apply
-- name    : Formalism.L2.Th1.A.ISer.subHom_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:04:20.015174+00:00
-- url     : https://prove2.me/theorems/a3d696bb-826e-4b13-aef4-ec5274700059
-- title:
--   ISer: sub Hom apply
-- statement:
--   The ISer construction uses the sub Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/EqWSerSubst.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/EqWSerSubst.lean#L18-L21

import Definitions.hex_13.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementC
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.ISer
variable {R : Type u} [CommRing R]

theorem Formalism.L2.Th1.A.ISer.subHom_apply (s : R⟦X⟧) (hs : constantCoeff s = 0) (f : R⟦X⟧) :
    subHom s hs f = f.subst s := by sorry
