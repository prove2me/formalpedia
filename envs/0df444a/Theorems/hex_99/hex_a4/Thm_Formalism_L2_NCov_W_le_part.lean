-- Prove2me | Theorems.hex_99.hex_a4.Thm_Formalism_L2_NCov_W_le_part
-- name    : Formalism.L2.NCov.W_le_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:13.865134+00:00
-- url     : https://prove2.me/theorems/99a429c2-34fa-5e80-862f-3eee5ad4791c
-- title:
--   NCov: W le part
-- statement:
--   The NCov construction uses the W le part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L51-L52

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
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
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable [IsLocalRing O]

theorem Formalism.L2.NCov.W_le_part (T : Subalgebra O (End K V)) (ψ : T →ₐ[O] O) : W T (pt ψ) ≤ part T (cls ψ) := by sorry
