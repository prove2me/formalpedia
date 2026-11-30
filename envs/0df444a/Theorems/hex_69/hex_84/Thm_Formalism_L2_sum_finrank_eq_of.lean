-- Prove2me | Theorems.hex_69.hex_84.Thm_Formalism_L2_sum_finrank_eq_of
-- name    : Formalism.L2.sum_finrank_eq_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:27:19.386689+00:00
-- url     : https://prove2.me/theorems/69846a6e-1c86-53eb-8cd6-c6601e55cdce
-- title:
--   L2: sum finrank eq of
-- statement:
--   The L2 construction uses the sum finrank eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L94-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L94-L119

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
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
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.sum_finrank_eq_of (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl}
    (hg : (∀ a ∈ heckeGens T.B j w, ∀ b ∈ heckeGens T.B j w, Commute a b) ∧
      (∀ a ∈ heckeGens T.B j w, ⨆ μ, a.maxGenEigenspace μ = ⊤) ∧
      (∀ a ∈ heckeGens T.B j w, ∀ μ, a.maxGenEigenspace μ ≠ ⊥ →
        μ ∈ (algebraMap (T.B.Oc j w) (FractionRing (T.B.Oc j w))).range))
    (hall : ∀ I : Ideal (heckeAlg T.B j w), I.IsMaximal → ∃ i ∈ D.nd.locs j w, T.mx j w i = I) :
    ∑ i ∈ D.nd.locs j w, finrank (D.nd.O i) (D.nd.Mt i) =
      finrank D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) := by sorry
