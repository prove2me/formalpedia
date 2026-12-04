-- Prove2me | Theorems.hex_aa.hex_a2.Thm_Formalism_L2_KerInert_stdInt
-- name    : Formalism.L2.KerInert.stdInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:39:29.146639+00:00
-- url     : https://prove2.me/theorems/aaa2e789-4584-520d-a885-313943c06a97
-- title:
--   Ker Inert: std Int
-- statement:
--   The Ker Inert construction uses the std Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L35-L53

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

theorem Formalism.L2.KerInert.stdInt (hComb : CombFact) (hPair : PairFact) (hAlg : AlgFact) (hLin : PSerLin) (hStd : StdStep)
    (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt)
    {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (χ : IdE D → ℂ) (hχ : IsChi D χ) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (lam : Qbar →+* ℂ_[p]) (N N' : ℕ)
    (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hA : admitted D N N' M M') (hE : EqAt D p (Formalism.MainNotions.StandardLatticesGL3.stdL D N) M) (hE' : EqAt D p (Formalism.MainNotions.StandardLatticesGL3.stdL D N') M')
    (t : VC D N N') (ht : TorsPrime D p (La D B.tor M M') t) :
    IntS D B.tor p lam M M' (pSer D lam (U D B.tor t (B.eNat χ N N' M M'))) := by sorry
