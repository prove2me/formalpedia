-- Prove2me | Theorems.hex_5e.hex_d0.Thm_P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1
-- name    : P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:19.790891+00:00
-- url     : https://prove2.me/theorems/5ed0cd4e-f206-5bb4-ad60-5179a824e42c
-- title:
--   P2 M Global Theory Chart Push c  push 863c38f6fba1: P2 M Global Theory Chart Push c  push 863c38f6fba1
-- statement:
--   The P2 M Global Theory Chart Push c  push 863c38f6fba1 construction uses the P2 M Global Theory Chart Push c  push 863c38f6fba1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L74-L82

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)

theorem P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1 {T : Over X} {T' : Over X'} (h : T'.left ⟶ T.left) {a' b' : T' ⟶ t'.G} {a b : T ⟶ t.G}
    (ha : a'.left ≫ ν.φ = h ≫ a.left) (hb : b'.left ≫ ν.φ = h ≫ b.left) (I : ULift.{0} (Finset (Fin 2))) :
    cφG t' ![a', b'] I ≫ ν.φ = h ≫ cφG t ![a, b] I := by sorry

alias «GlobalTheory».«ChartPush».«cφ_push» := P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1
