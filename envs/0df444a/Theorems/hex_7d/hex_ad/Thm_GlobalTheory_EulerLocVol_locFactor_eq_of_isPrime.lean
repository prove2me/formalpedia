-- Prove2me | Theorems.hex_7d.hex_ad.Thm_GlobalTheory_EulerLocVol_locFactor_eq_of_isPrime
-- name    : GlobalTheory.EulerLocVol.locFactor_eq_of_isPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:31.848622+00:00
-- url     : https://prove2.me/theorems/7dad1d20-d2be-4ef6-a1cd-0f465cc00b43
-- title:
--   Euler Loc Vol: loc Factor eq of is Prime
-- statement:
--   The Euler Loc Vol construction uses the loc Factor eq of is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodLocalVolumeFactorLeZeta.lean#L10-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodLocalVolumeFactorLeZeta.lean#L10-L83

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_af.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBound
import Definitions.hex_b7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.EulerLocVol

theorem GlobalTheory.EulerLocVol.locFactor_eq_of_isPrime (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (hr : 1 ≤ r)
    (hw : (v.asIdeal.map (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E))).IsPrime) :
    locFactor E r v = ∏ i ∈ Finset.Icc 2 r, (1 - (-1) ^ i * ((Ideal.absNorm v.asIdeal : ℝ) ^ i)⁻¹) := by sorry
