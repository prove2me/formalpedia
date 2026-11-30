-- Prove2me | Theorems.hex_7c.hex_5d.Thm_GroundTheory_Global_emultiplicity_relNorm
-- name    : GroundTheory.Global.emultiplicity_relNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:40:07.1+00:00
-- url     : https://prove2.me/theorems/7c5d2b27-fcd4-47fe-acc7-5c9a2c47bcb1
-- title:
--   Global: emultiplicity rel Norm
-- statement:
--   The Global construction uses the emultiplicity rel Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/RelativeDiscriminant.lean#L81-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/RelativeDiscriminant.lean#L81-L99

import Mathlib
import Definitions.hex_3d.hex_9b.Def_GroundTheory_GlobalFields_SemilocalAlgebras_ContinuousCompletionMap
import Definitions.hex_81.hex_98.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Module
open GroundTheory GroundTheory.Global
variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.emultiplicity_relNorm (I : Ideal (𝓞 M)) (hI : I ≠ ⊥) :
    emultiplicity v.asIdeal (Ideal.relNorm (𝓞 K) I) =
      ∑ w : SemiLocal.PlacesOver M v,
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℕ∞) * emultiplicity w.1.asIdeal I := by sorry
