-- Prove2me | Theorems.hex_94.hex_6e.Thm_PositivityTheory_Lord_lOrd_even
-- name    : PositivityTheory.Lord.lOrd_even
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:33:52.596491+00:00
-- url     : https://prove2.me/theorems/946eacd0-3228-5a84-b36a-ba32e6cccb08
-- title:
--   Lord: l Ord even
-- statement:
--   The Lord construction uses the l Ord even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaInvPoOfOneLt.lean#L31-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaInvPoOfOneLt.lean#L31-L76

import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
import Definitions.hex_82.hex_64.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_FactorDifferentiable
import Definitions.hex_c9.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_FinMod
import Definitions.hex_2a.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaEGrouped
import Definitions.hex_7e.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_NormESpZpow
import Definitions.hex_98.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaInvPoOfOneLt
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_ef.hex_0f.Thm_GroundTheory_Global_meromorphicOn_continuedDedekindZeta
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain Filter Topology HeckeCharacterZeroLocus.SiegelWeilU
open GroundTheory.Global (continuedDedekindZeta meromorphicOn_continuedDedekindZeta)
open PositivityTheory.SiegelWeilFormula.Gen (eSp LOrd)
open PositivityTheory PositivityTheory.Lord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.Lord.lOrd_even (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (S : Finset (HeightOneSpectrum (𝓞 F))) (j : ℤ)
    (hj : Even j) :
    ∃ Z : ℂ → ℂ, MeromorphicOn Z Set.univ ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
        1 - eSp E v.1 ^ j * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s)) (Z s)) ∧
      PO Z (j : ℂ) (if 1 ≤ j then 0 else if j = 0 then S.card + Module.finrank ℚ F - 1
        else Module.finrank ℚ F) := by sorry
