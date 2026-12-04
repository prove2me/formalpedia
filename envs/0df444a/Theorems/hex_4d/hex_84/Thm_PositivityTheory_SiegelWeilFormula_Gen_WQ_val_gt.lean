-- Prove2me | Theorems.hex_4d.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_val_gt
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.val_gt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:29:22.929011+00:00
-- url     : https://prove2.me/theorems/4d84abea-adf3-598c-87df-4847712c2ff1
-- title:
--   WQ: val gt
-- statement:
--   The WQ construction uses the val gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/LamTendsto.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/LamTendsto.lean#L12-L42

import Definitions.hex_e0.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
import Definitions.hex_07.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_LamTendsto
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.val_gt (S : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 F) → ℂ) (hc : ∀ v, ‖c v‖ ≤ 1)
    (Z H : ℂ → ℂ)
    (hp : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v // v ∉ S} => 1 - c v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s)) (Z s))
    (j : ℂ) (hj : 1 < j.re) (hH : AnalyticAt ℂ H j) (he : ∀ᶠ s in 𝓝[≠] j, H s = Z s) : H j = Z j := by sorry
