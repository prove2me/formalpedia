-- Prove2me | Theorems.hex_d5.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_sec
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdRp_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:04:37.045735+00:00
-- url     : https://prove2.me/theorems/d5ed64a8-facd-4b55-a19c-db3a6be5444d
-- title:
--   Etale Weight Gaps: pd Rp sec
-- statement:
--   The Etale Weight Gaps construction uses the pd Rp sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L747-L758
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L747-L758

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdRp_sec (p : Idx D j N) (i : Fin (WeightFamilies.dimY D j + 1)) :
    pdRp X la N p (sec X la w i) = if p.1 = i then emb X la N (X.inc wL (w p.2)) else 0 := by sorry
