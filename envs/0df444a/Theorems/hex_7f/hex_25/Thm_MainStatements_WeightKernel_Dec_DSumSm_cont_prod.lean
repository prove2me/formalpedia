-- Prove2me | Theorems.hex_7f.hex_25.Thm_MainStatements_WeightKernel_Dec_DSumSm_cont_prod
-- name    : MainStatements.WeightKernel.Dec.DSumSm.cont_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:46:16.681917+00:00
-- url     : https://prove2.me/theorems/7f25ba48-abf3-53f3-ad07-4d29aa775af8
-- title:
--   DSum Sm: cont prod
-- statement:
--   The DSum Sm construction uses the cont prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/DSumSm.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/DSumSm.lean#L28-L36

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_88.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_DSumSm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.Dec MainStatements.WeightKernel.Dec.DSumSm

theorem MainStatements.WeightKernel.Dec.DSumSm.cont_prod {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] :
    ∀ (k : ℕ) (γ : Fin k → ℝ → G), (∀ i, Continuous (γ i)) →
      Continuous fun t : Fin k → ℝ => (List.ofFn fun i => γ i (t i)).prod
  := by sorry
