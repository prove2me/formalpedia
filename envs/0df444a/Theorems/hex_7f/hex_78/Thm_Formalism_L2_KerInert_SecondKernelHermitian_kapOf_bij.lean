-- Prove2me | Theorems.hex_7f.hex_78.Thm_Formalism_L2_KerInert_SecondKernelHermitian_kapOf_bij
-- name    : Formalism.L2.KerInert.SecondKernelHermitian.kapOf_bij
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:35.327938+00:00
-- url     : https://prove2.me/theorems/7f78c23c-9f70-5dcb-9519-7c1a6b3014b5
-- title:
--   Second Kernel Hermitian: kap Of bij
-- statement:
--   The Second Kernel Hermitian construction uses the kap Of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K2Hermitian.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K2Hermitian.lean#L166-L172

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelHermitian
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3

theorem Formalism.L2.KerInert.SecondKernelHermitian.kapOf_bij {p : ℕ} [Fact p.Prime] (X : Sys p) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T) (j : ℕ) :
    Function.Bijective (Formalism.L2.G.Pend.kapOf X pos j) := by sorry
