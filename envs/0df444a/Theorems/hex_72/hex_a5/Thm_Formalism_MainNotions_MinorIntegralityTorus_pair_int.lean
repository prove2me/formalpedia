-- Prove2me | Theorems.hex_72.hex_a5.Thm_Formalism_MainNotions_MinorIntegralityTorus_pair_int
-- name    : Formalism.MainNotions.MinorIntegralityTorus.pair_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:31.0375+00:00
-- url     : https://prove2.me/theorems/72a5930d-429a-5c32-a602-982c363dd31b
-- title:
--   Minor Integrality Torus: pair int
-- statement:
--   The Minor Integrality Torus construction uses the pair int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L129-L141

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.MinorIntegralityTorus.pair_int {Λ : Submodule (𝓞 D.host.E) (hS D).V} (hU : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ)
    {x y : (hS D).V} (hx : x ∈ Λ) (hy : y ∈ Λ) : IsIntegral ℤ ((hS D).hT y x) := by sorry
