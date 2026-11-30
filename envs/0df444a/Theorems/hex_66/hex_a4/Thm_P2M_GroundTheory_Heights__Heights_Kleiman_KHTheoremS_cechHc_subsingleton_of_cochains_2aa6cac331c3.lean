-- Prove2me | Theorems.hex_66.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechHc_subsingleton_of_cochains_2aa6cac331c3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechHc_subsingleton_of_cochains_2aa6cac331c3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:18.29423+00:00
-- url     : https://prove2.me/theorems/66a46283-2d87-50de-9950-d3adecc81a8c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cech Hc subsingleton of cochains 2aa6cac331c3: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cech Hc subsingleton of cochains 2aa6cac3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cech Hc subsingleton of cochains 2aa6cac331c3 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S cech Hc subsingleton of cochains 2aa6cac331c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L23-L29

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechHc_subsingleton_of_cochains_2aa6cac331c3 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] (𝓜 : (K → ℤ) → Submodule S M) (c : K → ℤ) (n : ℕ)
    (h : Subsingleton (KH.CechC S ι M n)) : Subsingleton (KH.cechHc ι 𝓜 c n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«cechHc_subsingleton_of_cochains» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechHc_subsingleton_of_cochains_2aa6cac331c3
