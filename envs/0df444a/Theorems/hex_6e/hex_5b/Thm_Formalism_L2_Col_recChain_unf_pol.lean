-- Prove2me | Theorems.hex_6e.hex_5b.Thm_Formalism_L2_Col_recChain_unf_pol
-- name    : Formalism.L2.Col.recChain_unf_pol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:40:37.692483+00:00
-- url     : https://prove2.me/theorems/6e5bb856-a4cb-52be-af09-bd9bf1221dcf
-- title:
--   Col: rec Chain unf pol
-- statement:
--   The Col construction uses the rec Chain unf pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainUnfOne.lean#L208-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainUnfOne.lean#L208-L212

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
variable {W Λ}

theorem Formalism.L2.Col.recChain_unf_pol (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1)))
    (T : ThetaDat W Λ u) (h : T.Comparison₂ G kk) (i : ℕ) (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) (Q : Pol ℂ X.Tau (R.N i)) :
    (recChain hX σ₀ G u (ChainArg.ofTheta kk T h)).unf i L L' (polFn σ₀ (R.N i) Q) =
      polFn σ₀ (R.N (i + 1)) (jetMap (ι := X.Tau) (jetC T.cD (T.Th i L L')) (fun _ => 0) Q) := by sorry
