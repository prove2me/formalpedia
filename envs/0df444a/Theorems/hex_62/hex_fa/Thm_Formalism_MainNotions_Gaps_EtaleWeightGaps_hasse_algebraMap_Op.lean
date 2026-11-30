-- Prove2me | Theorems.hex_62.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap_Op
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_algebraMap_Op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:08.637356+00:00
-- url     : https://prove2.me/theorems/62fa191d-f9c6-54ec-9a45-4a1a04501d8f
-- title:
--   Etale Weight Gaps: hasse algebra Map Op
-- statement:
--   The Etale Weight Gaps construction uses the hasse algebra Map Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L809-L813
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L809-L813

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_algebraMap_Op (β : Idx D j N →₀ ℕ) (x : Op X la N) :
    hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (algebraMap (Op X la N) (Rp X la N) x)) =
      algebraMap (Rp X la N) (Lc X la w) (algebraMap (Op X la N) (Rp X la N) (hasseOp X la N β x)) := by sorry
