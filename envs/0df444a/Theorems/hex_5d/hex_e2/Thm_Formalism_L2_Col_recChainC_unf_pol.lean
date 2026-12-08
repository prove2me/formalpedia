-- Prove2me | Theorems.hex_5d.hex_e2.Thm_Formalism_L2_Col_recChainC_unf_pol
-- name    : Formalism.L2.Col.recChainC_unf_pol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:06:17.48722+00:00
-- url     : https://prove2.me/theorems/5de24ef8-8ccd-5f55-8809-dcafbbbe2cd1
-- title:
--   Col: rec Chain C unf pol
-- statement:
--   The Col construction uses the rec Chain C unf pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L260-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L260-L264

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (Am : Amb X) (u : Pr.Word)
variable (Ξ : XiFamC Λ u)
variable {W Λ Ch sel mu cst Am u Ξ}

theorem Formalism.L2.Col.recChainC_unf_pol (hX : X.Ok) {σ₀ : X.K →+* ℂ} {G : ChainGlob W σ₀} (hE : XiEquivC W Λ Ch sel mu cst Am u Ξ)
    (H : XiHypC W Λ Ch sel mu cst Am u Ξ G) (i : ℕ) (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) (Q : Pol ℂ X.Tau (R.N i)) :
    (recChainC hX σ₀ G u (ChainArgC.ofXi hE H)).unf i c c' (polFn σ₀ (R.N i) Q) =
      polFn σ₀ (R.N (i + 1)) (jetMap (ι := X.Tau) (jetC Am.cD (xiThC W Λ sel mu cst Am u Ξ i c c')) (fun _ => 0) Q) := by sorry
