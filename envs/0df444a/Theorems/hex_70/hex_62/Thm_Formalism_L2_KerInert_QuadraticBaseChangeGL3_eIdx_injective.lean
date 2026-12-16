-- Prove2me | Theorems.hex_70.hex_62.Thm_Formalism_L2_KerInert_QuadraticBaseChangeGL3_eIdx_injective
-- name    : Formalism.L2.KerInert.QuadraticBaseChangeGL3.eIdx_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:05:15.594513+00:00
-- url     : https://prove2.me/theorems/706204db-49f9-53ca-8e28-f079ae5db821
-- title:
--   Quadratic Base Change GL3: e Idx injective
-- statement:
--   The Quadratic Base Change GL3 construction uses the e Idx injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L80-L85

import Definitions.hex_e0.hex_ad.Def_Formalism_LocalToGlobal_InertKernelTheory_DelPolOfTies
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries

theorem Formalism.L2.KerInert.QuadraticBaseChangeGL3.eIdx_injective {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
    (j : ℕ) (hN : RankTie X D j) : Function.Injective (eIdx X D pos j hN) := by sorry
