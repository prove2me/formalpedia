-- Prove2me | Theorems.hex_b5.hex_38.Thm_Formalism_L2_KerInert_intInert_of
-- name    : Formalism.L2.KerInert.intInert_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:13.999573+00:00
-- url     : https://prove2.me/theorems/b53853b8-104a-53ab-9a83-3548ac5b4b72
-- title:
--   Ker Inert: int Inert of
-- statement:
--   The Ker Inert construction uses the int Inert of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L79-L91

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem Formalism.L2.KerInert.intInert_of (hComb : CombFact) (hPair : PairFact) (hWA : WeakApprox) (hPT : PullTors) (hPull : PullFact)
    (hAlg : AlgFact) (hLin : PSerLin) (hStd : StdStep) (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt) :
    IntInert := by sorry
