-- Prove2me | Theorems.hex_b8.hex_9a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tayRp_isCst_emb
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.tayRp_isCst_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:38:16.496742+00:00
-- url     : https://prove2.me/theorems/b89ab66a-8783-5559-b63b-a852e2bf0d67
-- title:
--   Etale Weight Gaps: tay Rp is Cst emb
-- statement:
--   The Etale Weight Gaps construction uses the tay Rp is Cst emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L682-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L682-L684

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.tayRp_isCst_emb (F : X.Forms) : Tay.IsCst (tayRp X la N) (emb X la N F) := by sorry
