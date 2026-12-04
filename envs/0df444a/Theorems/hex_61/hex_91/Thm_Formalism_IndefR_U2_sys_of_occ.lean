-- Prove2me | Theorems.hex_61.hex_91.Thm_Formalism_IndefR_U2_sys_of_occ
-- name    : Formalism.IndefR.U2.sys_of_occ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:06:03.432543+00:00
-- url     : https://prove2.me/theorems/61915cd5-55b8-5f7d-bc2e-efbb16cb6fa2
-- title:
--   U2: sys of occ
-- statement:
--   The U2 construction uses the sys of occ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L102-L108

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}

theorem Formalism.IndefR.U2.sys_of_occ {I V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {op : I → Module.End ℂ V}
    (hc : Formalism.L2.Col.PairComm op) {S : (I → ℂ) → Prop} {W : Submodule ℂ V} (hW : W ≤ Formalism.L2.Col.eigSum op S)
    {c : I → ℂ} {w : V} (hw : ∀ i, op i w = c i • w) (hwW : w ∈ W) (hw0 : w ≠ 0) : S c := by sorry
