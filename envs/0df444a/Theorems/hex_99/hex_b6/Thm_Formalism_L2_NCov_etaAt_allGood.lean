-- Prove2me | Theorems.hex_99.hex_b6.Thm_Formalism_L2_NCov_etaAt_allGood
-- name    : Formalism.L2.NCov.etaAt_allGood
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:36:57.771834+00:00
-- url     : https://prove2.me/theorems/99b690f4-762f-5821-aa17-98940962a6eb
-- title:
--   NCov: eta At all Good
-- statement:
--   The NCov construction uses the eta At all Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L478-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L478-L492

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
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O]

theorem Formalism.L2.NCov.etaAt_allGood (T : Subalgebra O (End K V)) (Λ : Submodule O V) (G : Set (T →ₐ[O] O)) (l : ℕ)
    (𝔪 : Ideal T) (h : ∀ ψ, cls ψ = 𝔪 → ψ ∈ G) : etaAt T Λ G l 𝔪 = 0 := by sorry
