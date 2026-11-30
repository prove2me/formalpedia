-- Prove2me | Theorems.hex_86.hex_b6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_bcV
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdRp_bcV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:02.77126+00:00
-- url     : https://prove2.me/theorems/86b6744e-9699-4f24-a18a-e38c1f0d0b39
-- title:
--   Etale Weight Gaps: pd Rp bc V
-- statement:
--   The Etale Weight Gaps construction uses the pd Rp bc V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L668-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L668-L668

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdRp_bcV (p : Idx D j N) (v : X.Vl la) : pdRp X la N p (bcV X la N v) = 0 := by sorry
