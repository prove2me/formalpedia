-- Prove2me | Theorems.hex_5e.hex_b6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_of_isCst
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_of_isCst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:38:20.917706+00:00
-- url     : https://prove2.me/theorems/5eb64b80-5d0d-5b9b-8821-ff1c43966a67
-- title:
--   Etale Weight Gaps: hasse Rp of is Cst
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp of is Cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L692-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L692-L696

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_of_isCst {t : Rp X la N} (ht : Tay.IsCst (tayRp X la N) t) (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β t = if β = 0 then t else 0 := by sorry
