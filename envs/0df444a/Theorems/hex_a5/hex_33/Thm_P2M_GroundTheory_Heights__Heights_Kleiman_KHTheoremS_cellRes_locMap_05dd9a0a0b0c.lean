-- Prove2me | Theorems.hex_a5.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cellRes_locMap_05dd9a0a0b0c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cellRes_locMap_05dd9a0a0b0c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:07.59444+00:00
-- url     : https://prove2.me/theorems/a533ad4c-0f51-5775-ad85-b97ea45eaa4b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cell Res loc Map 05dd9a0a0b0c: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cell Res loc Map 05dd9a0a0b0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cell Res loc Map 05dd9a0a0b0c construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cell Res loc Map 05dd9a0a0b0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L86-L97

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cellRes_locMap_05dd9a0a0b0c {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [AddCommGroup N]
    [Module (MRingOver S ι) N] (g : M →ₗ[MRingOver S ι] N) (J I : ∀ k, Finset (ι k))
    (x : LocalizedModule (KH.cellMon S J) M) :
    KH.cellRes S N J I (lmap (KH.cellMon S J) g x) =
      lmap (KH.cellMon S I) g (KH.cellRes S M J I x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«cellRes_locMap» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cellRes_locMap_05dd9a0a0b0c
