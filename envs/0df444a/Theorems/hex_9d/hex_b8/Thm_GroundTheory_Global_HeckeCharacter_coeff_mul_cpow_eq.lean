-- Prove2me | Theorems.hex_9d.hex_b8.Thm_GroundTheory_Global_HeckeCharacter_coeff_mul_cpow_eq
-- name    : GroundTheory.Global.HeckeCharacter.coeff_mul_cpow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:44.467292+00:00
-- url     : https://prove2.me/theorems/9db83870-e2d1-58ca-b22f-bd2ac57936e7
-- title:
--   Hecke Character: coeff mul cpow eq
-- statement:
--   The Hecke Character construction uses the coeff mul cpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L70-L79

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.coeff_mul_cpow_eq {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ χ.conductor)
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (t : ℝ) :
    χ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((t : ℂ) * I)) =
      χ.toIdele (finiteEmbedding v π) *
        ((ideleModule K (finiteEmbedding v π) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by sorry
