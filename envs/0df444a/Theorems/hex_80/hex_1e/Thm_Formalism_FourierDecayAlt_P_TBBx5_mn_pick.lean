-- Prove2me | Theorems.hex_80.hex_1e.Thm_Formalism_FourierDecayAlt_P_TBBx5_mn_pick
-- name    : Formalism.FourierDecayAlt.P.TBBx5.mn_pick
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:43:24.730081+00:00
-- url     : https://prove2.me/theorems/801ec726-c1f3-5ec1-b8b4-8cec3890842b
-- title:
--   TBBx5: mn pick
-- statement:
--   The TBBx5 construction uses the mn pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L211-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L211-L231

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.TBBx5.mn_pick (Λ x L E₁ E₂ : ℝ) (K : ℕ) (hx : 0 ≤ x) (h₁ : L ≤ E₁)
    (h₂ : 0 < x → x ^ K * L ≤ Λ ^ K * E₂) :
    L ≤ TBB.mn Λ K x * E₁ ∨ L ≤ TBB.mn Λ K x * E₂ := by sorry
