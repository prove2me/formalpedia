-- Prove2me | Theorems.hex_b1.hex_fe.Thm_Formalism_MainNotions_PlaneGram_br_glAct_single
-- name    : Formalism.MainNotions.PlaneGram.br_glAct_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:34.428237+00:00
-- url     : https://prove2.me/theorems/b1fe9989-2cb9-5b8c-a973-9149ce50d3bc
-- title:
--   Plane Gram: br gl Act single
-- statement:
--   The Plane Gram construction uses the br gl Act single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L156-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L156-L165

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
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
open Formalism.MainNotions.G
variable {K : Type} [Field K]

theorem Formalism.MainNotions.PlaneGram.br_glAct_single {L : Type} [Fintype L] {r : ℕ} (LL : Letters L) (i : L) (hi : LL.vec i = true)
    (a b : Fin r) (F : MvPolynomial (L × Fin r) K) :
    glAct K LL ({i} : Set L) a b F = X (i, a) * pderiv (i, b) F := by sorry
