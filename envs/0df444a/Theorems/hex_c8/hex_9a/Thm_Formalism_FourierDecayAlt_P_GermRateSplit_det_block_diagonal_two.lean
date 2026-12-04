-- Prove2me | Theorems.hex_c8.hex_9a.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_block_diagonal_two
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.det_block_diagonal_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:17.549909+00:00
-- url     : https://prove2.me/theorems/c89ab224-f59c-5aed-a260-d73ac12f9cc8
-- title:
--   Germ Rate Split: det block diagonal two
-- statement:
--   The Germ Rate Split construction uses the det block diagonal two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L300-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L300-L303

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.GermRateSplit.det_block_diagonal_two {p s : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (Dm : Matrix (Fin s) (Fin s) ℂ) :
    (U.blk2 A 0 0 Dm).det = A.det * Dm.det := by sorry
