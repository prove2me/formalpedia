-- Prove2me | Theorems.hex_82.hex_c5.Thm_P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2
-- name    : P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:17:55.878743+00:00
-- url     : https://prove2.me/theorems/82c58e27-d817-55f2-a27f-63d240821b14
-- title:
--   P2 M Formalism L2 Loc Gap Gal norm  Z sub le 66d5380589e2: P2 M Formalism L2 Loc Gap Gal norm  Z sub le 66d5380589e2
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal norm  Z sub le 66d5380589e2 construction uses the P2 M Formalism L2 Loc Gap Gal norm  Z sub le 66d5380589e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L20-L29

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2 (g : GQ l) (k c : ℕ) (h : ∀ z : Om l, z ^ (l ^ k) = 1 → g z = z ^ c) :
    ‖((χZ l g : ℤ_[l]ˣ) : ℤ_[l]) - (c : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«norm_χZ_sub_le» := P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2
