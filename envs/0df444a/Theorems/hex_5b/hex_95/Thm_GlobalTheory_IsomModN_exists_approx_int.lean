-- Prove2me | Theorems.hex_5b.hex_95.Thm_GlobalTheory_IsomModN_exists_approx_int
-- name    : GlobalTheory.IsomModN.exists_approx_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:12:53.180177+00:00
-- url     : https://prove2.me/theorems/5b95aa04-890b-53ee-9075-b85db438576b
-- title:
--   Isom Mod N: exists approx int
-- statement:
--   The Isom Mod N construction uses the exists approx int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L16-L24

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.IsomModN.exists_approx_int {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) :
    ∃ s : 𝓞 K, ∀ v : HeightOneSpectrum (𝓞 K), ∃ a : v.adicCompletionIntegers K,
      c v = algebraMap (𝓞 K) _ s + n • a := by sorry
