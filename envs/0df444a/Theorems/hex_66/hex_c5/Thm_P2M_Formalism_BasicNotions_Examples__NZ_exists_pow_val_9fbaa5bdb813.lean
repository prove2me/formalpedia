-- Prove2me | Theorems.hex_66.hex_c5.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_pow_val_9fbaa5bdb813
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_exists_pow_val_9fbaa5bdb813
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:34.20345+00:00
-- url     : https://prove2.me/theorems/66c5fd48-217a-51e9-a730-90e4c2973236
-- title:
--   P2 M Formalism Basic Notions Examples  NZ exists pow val 9fbaa5bdb813: P2 M Formalism Basic Notions Examples  NZ exists pow val 9fbaa5bdb813
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ exists pow val 9fbaa5bdb813 construction uses the P2 M Formalism Basic Notions Examples  NZ exists pow val 9fbaa5bdb813 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L35-L42

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_exists_pow_val_9fbaa5bdb813 (v : HeightOneSpectrum (𝓞 K)) (b : 𝓞 K) (hb : b ≠ 0) :
    ∃ m : ℕ, ∀ a ∈ v.asIdeal ^ m, v.valuation K (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«exists_pow_val» := P2M_Formalism_BasicNotions_Examples__NZ_exists_pow_val_9fbaa5bdb813
