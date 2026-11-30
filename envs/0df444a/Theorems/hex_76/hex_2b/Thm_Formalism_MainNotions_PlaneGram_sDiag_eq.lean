-- Prove2me | Theorems.hex_76.hex_2b.Thm_Formalism_MainNotions_PlaneGram_sDiag_eq
-- name    : Formalism.MainNotions.PlaneGram.sDiag_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:27.918417+00:00
-- url     : https://prove2.me/theorems/762bfcb7-c1c2-56d4-830a-b75be97f94a9
-- title:
--   Plane Gram: s Diag eq
-- statement:
--   The Plane Gram construction uses the s Diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L148-L157

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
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
variable {K : Type} [Field K]

theorem Formalism.MainNotions.PlaneGram.sDiag_eq (r : ℕ) [NeZero r] (n : ℤ) :
    sDiag K r n = Matrix.diagonal (fun a => if a = Formalism.MainNotions.G.lastIdx r then (LaurentPolynomial.T n : LauF K r) else 1) := by sorry
