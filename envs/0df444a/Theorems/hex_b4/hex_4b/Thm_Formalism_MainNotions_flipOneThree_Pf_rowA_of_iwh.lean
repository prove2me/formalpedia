-- Prove2me | Theorems.hex_b4.hex_4b.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_of_iwh
-- name    : Formalism.MainNotions.flipOneThree.Pf.rowA_of_iwh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:05:02.288441+00:00
-- url     : https://prove2.me/theorems/b44b030f-ba38-548d-b22f-5812971e1b14
-- title:
--   Pf: row A of iwh
-- statement:
--   The Pf construction uses the row A of iwh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L10-L13

import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
import Definitions.hex_8c.hex_58.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDbasisLemmas
import Definitions.hex_aa.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DPsiMonomialIwh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.rowA_of_iwh {K : Type} [CommRing K] {k n : ℕ} {f : MvPolynomial (Fin k × Fin n) K} {μ : Fin k → ℕ}
    (h : IsWeightedHomogeneous (rowW k n) f μ) (a : Fin k) : RowA a f (μ a) := by sorry
