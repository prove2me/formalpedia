-- Prove2me | Theorems.hex_78.hex_1f.Thm_Formalism_MainNotions_PlaneGram_Br_fock_rename
-- name    : Formalism.MainNotions.PlaneGram.Br.fock_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:46:44.301418+00:00
-- url     : https://prove2.me/theorems/781f0bc4-a8e3-574e-b304-d5dacdcae28f
-- title:
--   Br: fock rename
-- statement:
--   The Br construction uses the fock rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L23-L30

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {K : Type} [Field K] {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
include hf

theorem Formalism.MainNotions.PlaneGram.Br.fock_rename (F G : MvPolynomial σ K) : fock (rename f F) (rename f G) = fock F G := by sorry
