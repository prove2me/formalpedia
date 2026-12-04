-- Prove2me | Theorems.hex_99.hex_d7.Thm_Formalism_L2_KerInert_K2_ker_add
-- name    : Formalism.L2.KerInert.K2.ker_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:09:37.012342+00:00
-- url     : https://prove2.me/theorems/99d73106-1c95-5801-aa1b-bc3b3b80eb52
-- title:
--   K2: ker add
-- statement:
--   The K2 construction uses the ker add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelNonzeroUnit.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelNonzeroUnit.lean#L37-L39

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.L2.KerInert.K2.ker_add (Y : Pend X) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (G1 G2 : (X.Pj j).Xsp) :
    Y.ker j La La' (G1 + G2) = Y.ker j La La' G1 + Y.ker j La La' G2 := by sorry
