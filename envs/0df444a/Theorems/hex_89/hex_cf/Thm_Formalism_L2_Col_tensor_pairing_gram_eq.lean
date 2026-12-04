-- Prove2me | Theorems.hex_89.hex_cf.Thm_Formalism_L2_Col_tensor_pairing_gram_eq
-- name    : Formalism.L2.Col.tensor_pairing_gram_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:00:44.324044+00:00
-- url     : https://prove2.me/theorems/89cf7ccb-8e54-5f61-9e9f-dec22892a0ad
-- title:
--   Col: tensor pairing gram eq
-- statement:
--   The Col construction uses the tensor pairing gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L80-L89

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable (K : Type) [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)

theorem Formalism.L2.Col.tensor_pairing_gram_eq (v : InfinitePlace K) (i j : VVIdx lam) :
    v.embedding (pairK lam (fun _ => 1) (bVV K lam i) (bVV K lam j)) =
      nfL lam (map v.embedding (bVVfun K lam i)) (map v.embedding (bVVfun K lam j)) := by sorry
