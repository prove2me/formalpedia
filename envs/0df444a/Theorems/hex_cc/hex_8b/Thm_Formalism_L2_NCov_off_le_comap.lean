-- Prove2me | Theorems.hex_cc.hex_8b.Thm_Formalism_L2_NCov_off_le_comap
-- name    : Formalism.L2.NCov.off_le_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:19.114135+00:00
-- url     : https://prove2.me/theorems/cc8be911-2901-524d-926d-24304a173285
-- title:
--   NCov: off le comap
-- statement:
--   The NCov construction uses the off le comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L23-L26

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {S : Set (End K V)} [IsLocalRing O]

theorem Formalism.L2.NCov.off_le_comap (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) {t : End K V} (ht : t ∈ Algebra.adjoin O S)
    (𝔪 : Ideal (Algebra.adjoin O S)) : off _ 𝔪 ≤ (off _ 𝔪).comap t := by sorry
