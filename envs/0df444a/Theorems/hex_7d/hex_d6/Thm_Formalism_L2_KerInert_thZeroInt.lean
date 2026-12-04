-- Prove2me | Theorems.hex_7d.hex_d6.Thm_Formalism_L2_KerInert_thZeroInt
-- name    : Formalism.L2.KerInert.thZeroInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:39:37.487481+00:00
-- url     : https://prove2.me/theorems/7dd65bfd-0c7a-5159-bfa1-7cc0125966bf
-- title:
--   Ker Inert: th Zero Int
-- statement:
--   The Ker Inert construction uses the th Zero Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L23-L33

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.KerInert.thZeroInt (hAlg : AlgFact) (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt)
    {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (χ : IdE D → ℂ) (hχ : IsChi D χ) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (lam : Qbar →+* ℂ_[p]) (N N' : ℕ) (hN : Even N) (hN' : Even N')
    (s : VC D N N') (hs : TorsPrime D p (La D B.tor (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) s) :
    IntS D B.tor p lam (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') (pSer D lam (U D B.tor s (B.thZero N N'))) := by sorry
