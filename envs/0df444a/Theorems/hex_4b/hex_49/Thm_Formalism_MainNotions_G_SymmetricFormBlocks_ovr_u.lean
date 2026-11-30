-- Prove2me | Theorems.hex_4b.hex_49.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ovr_u
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.ovr_u
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:16.413233+00:00
-- url     : https://prove2.me/theorems/4b49db97-7702-5205-bf6e-3446d7d446d6
-- title:
--   Symmetric Form Blocks: ovr u
-- statement:
--   The Symmetric Form Blocks construction uses the ovr u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L18-L22

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {s t : ℕ} (u : Fin t → Fin s)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.ovr_u (hu : Function.Injective u) (a : Fin s → ℕ) (n : Fin t → ℕ) (i : Fin t) : ovr u a n (u i) = n i := by sorry
