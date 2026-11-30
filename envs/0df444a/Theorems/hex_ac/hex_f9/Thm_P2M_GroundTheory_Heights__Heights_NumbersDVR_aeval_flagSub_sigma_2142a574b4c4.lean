-- Prove2me | Theorems.hex_ac.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_flagSub_sigma_2142a574b4c4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_flagSub_sigma_2142a574b4c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:39.052179+00:00
-- url     : https://prove2.me/theorems/acf9bc25-3c5f-5744-a014-d093f7be731c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR aeval flag Sub sigma 2142a574b4c4: P2 M Ground Theory Heights  Heights Numbers DVR aeval flag Sub sigma 2142a574b4c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR aeval flag Sub sigma 2142a574b4c4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR aeval flag Sub sigma 2142a574b4c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L55-L72

import Mathlib
import Definitions.hex_7a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutSpecialize
import Definitions.hex_0f.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTruncSpecialize
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_93.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutSpecialize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*} [AddCommGroup E]
  [Module Ω E]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_flagSub_sigma_2142a574b4c4 (w e : Module.Basis (Fin N) Ω E) (k j : Fin N) :
    aeval (fun i => X i - (∑ m, X m * C (w.repr (e m) k)) * C (e.repr (w k) i))
        (∑ i, X i * C (w.repr (e i) j) : MvPolynomial (Fin N) Ω) =
      (∑ i, X i * C (w.repr (e i) j)) - if k = j then ∑ i, X i * C (w.repr (e i) k) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«aeval_flagSub_sigma» := P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_flagSub_sigma_2142a574b4c4
