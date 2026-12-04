-- Prove2me | Theorems.hex_7a.hex_47.Thm_Formalism_MainNotions_Gaps_Loc_exists_spl
-- name    : Formalism.MainNotions.Gaps.Loc.exists_spl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:43:26.875308+00:00
-- url     : https://prove2.me/theorems/7a474896-0885-5e05-9af8-06360eb55142
-- title:
--   Loc: exists spl
-- statement:
--   The Loc construction uses the exists spl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocIdFr.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocIdFr.lean#L39-L53

import Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.Loc
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.MainNotions.Gaps.Loc.exists_spl {K : Type} [Field K] [Algebra F K] (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x)
    (h2 : Module.finrank F E = 2) (b : E) (hb0 : b ≠ 0) (hb : sig b = -b) (ψ : E →ₐ[F] K) :
    ∃ φ : E ⊗[F] K ≃+* K × K, (∀ x, φ (sigR sig K x) = swapR _ (φ x)) ∧
      (∀ a : K, φ ((1 : E) ⊗ₜ[F] a) = (a, a)) ∧ ∀ x : E, (φ (inclE (F := F) K x)).1 = ψ x := by sorry
