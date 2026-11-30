-- Prove2me | Theorems.hex_b3.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_fst_proj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.fst_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:39:00.684112+00:00
-- url     : https://prove2.me/theorems/b3975415-c248-4939-a983-a16125581620
-- title:
--   Adapted Ex: fst proj
-- statement:
--   The Adapted Ex construction uses the fst proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HermitianSignatureBasis.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HermitianSignatureBasis.lean#L14-L16

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_3e.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
variable {E : Type} [Field E] [NumberField E] {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  {ρ : 𝓞 E →+* Module.End K W} {ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)}

theorem GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.fst_proj (hact : ∀ a y, (ρH a y).1 = ρ a y.1) (σ : E →+* K) (y : W × Module.Dual K W) :
    (HT.eigProj ρH σ y).1 = HT.eigProj ρ σ y.1 := by sorry
