-- Prove2me | Theorems.hex_be.hex_45.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_iterPd_eq
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.iterPd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:02.028434+00:00
-- url     : https://prove2.me/theorems/be452f87-f2a4-50d1-b7da-d92c77632084
-- title:
--   Etale Weight Gaps: iter Pd eq
-- statement:
--   The Etale Weight Gaps construction uses the iter Pd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L839-L842
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L839-L842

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.iterPd_eq (β : Idx D j N →₀ ℕ) : iterPd X la w β =
    Finset.univ.noncommProd (fun p => ((pdLc X la w p : Lc X la w →ₗ[X.Kl la] Lc X la w) :
      Module.End (X.Kl la) (Lc X la w)) ^ β p)
      (fun p _ q _ _ => Commute.pow_pow (LinearMap.ext fun x => pdLc_comm X la w p q x) _ _) := by sorry
