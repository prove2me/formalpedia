-- Prove2me | Theorems.hex_6c.hex_89.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdOp_algebraMap
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdOp_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:08.212136+00:00
-- url     : https://prove2.me/theorems/6c897f2e-70ed-5f6e-b04a-db03235e5a6a
-- title:
--   Etale Weight Gaps: pd Op algebra Map
-- statement:
--   The Etale Weight Gaps construction uses the pd Op algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L565-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L565-L569

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdOp_algebraMap (p : Idx D j N) (f : Pol X la N) :
    pdOp X la N p (algebraMap (Pol X la N) (Op X la N) f) =
      algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f) := by sorry
