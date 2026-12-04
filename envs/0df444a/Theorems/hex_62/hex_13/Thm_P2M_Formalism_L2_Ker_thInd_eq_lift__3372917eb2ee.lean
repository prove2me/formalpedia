-- Prove2me | Theorems.hex_62.hex_13.Thm_P2M_Formalism_L2_Ker_thInd_eq_lift__3372917eb2ee
-- name    : P2M_Formalism_L2_Ker_thInd_eq_lift__3372917eb2ee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:41.889571+00:00
-- url     : https://prove2.me/theorems/6213d652-7f70-56da-9a30-30eab16970d2
-- title:
--   P2 M Formalism L2 Ker th Ind eq lift  3372917eb2ee: P2 M Formalism L2 Ker th Ind eq lift  3372917eb2ee
-- statement:
--   The P2 M Formalism L2 Ker th Ind eq lift  3372917eb2ee construction uses the P2 M Formalism L2 Ker th Ind eq lift  3372917eb2ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkThind.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkThind.lean#L79-L86

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))

theorem P2M_Formalism_L2_Ker_thInd_eq_lift__3372917eb2ee (hLa : A.LaHyp a b S) (hN : IsSdLat N) (hN' : IsSdLat N') (c : ℕ) (hc : 0 < c) (x s : HomE X.E a b)
    (hs : A.IsLift S N N' c x s) (z : VCx X.Tau a b) :
    A.thInd S N N' c x z =
      ((repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)).card : ℂ)⁻¹ *
        (alV A.d A.sc (embH (X.embC A.σ₀) A.δ s) *
          opU (HV A.sc) (-(embH (X.embC A.σ₀) A.δ s))
            (sumU (HV A.sc) (alV A.d A.sc) (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c)) (A.e a b N N')) z) := by sorry

alias «Formalism».«L2».«Ker».«thInd_eq_lift'» := P2M_Formalism_L2_Ker_thInd_eq_lift__3372917eb2ee
