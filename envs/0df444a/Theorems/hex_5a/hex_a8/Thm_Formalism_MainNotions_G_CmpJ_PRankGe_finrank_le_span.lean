-- Prove2me | Theorems.hex_5a.hex_a8.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_finrank_le_span
-- name    : Formalism.MainNotions.G.CmpJ.PRankGe.finrank_le_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:31:40.804954+00:00
-- url     : https://prove2.me/theorems/5aa81c90-3831-580b-afa8-d8c291805aa1
-- title:
--   PRank Ge: finrank le span
-- statement:
--   The PRank Ge construction uses the finrank le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypRankGe.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypRankGe.lean#L11-L25

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct

theorem Formalism.MainNotions.G.CmpJ.PRankGe.finrank_le_span {O Kf W : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf]
    [IsFractionRing O Kf] [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] (M : Submodule O W)
    [FiniteDimensional Kf (Submodule.span Kf (M : Set W))] :
    finrank O M ≤ finrank Kf (Submodule.span Kf (M : Set W)) := by sorry
