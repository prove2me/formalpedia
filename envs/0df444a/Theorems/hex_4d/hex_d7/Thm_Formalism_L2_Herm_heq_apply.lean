-- Prove2me | Theorems.hex_4d.hex_d7.Thm_Formalism_L2_Herm_heq_apply
-- name    : Formalism.L2.Herm.heq_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:28.130483+00:00
-- url     : https://prove2.me/theorems/4dd7c5d7-6b04-58b7-8da6-0a187da72f94
-- title:
--   Herm: heq apply
-- statement:
--   The Herm construction uses the heq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedQCJoint.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedQCJoint.lean#L27-L32

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_d0.hex_b1.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Herm.heq_apply {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C C' : ColumnChain R ι hc} (h : C' = C) (j : ℕ)
    (f : C'.cls j → C'.Y j → ℂ) (g : C.cls j → C.Y j → ℂ) (hfg : HEq f g) (c : C.cls j) (y : C.Y j) :
    f (Equiv.cast (congrArg (fun C => C.cls j) h.symm) c) (Equiv.cast (congrArg (fun C => C.Y j) h.symm) y) = g c y := by sorry
