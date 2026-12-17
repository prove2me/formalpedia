-- Prove2me | Theorems.hex_a0.hex_e5.Thm_GlobalTheory_HermFrame_extTrace_chg_of_block_eq_zero
-- name    : GlobalTheory.HermFrame.extTrace_chg_of_block_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:02.170037+00:00
-- url     : https://prove2.me/theorems/a0e53a3f-4096-5709-97ef-fa97ce26c817
-- title:
--   Herm Frame: ext Trace chg of block eq zero
-- statement:
--   The Herm Frame construction uses the ext Trace chg of block eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L36-L71

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
import Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameFormNormSqEq
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open scoped ComplexOrder
open GlobalTheory.HermFrame Filter Topology ComplexConjugate
open GlobalTheory GlobalTheory.HermFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
open Matrix

theorem GlobalTheory.HermFrame.extTrace_chg_of_block_eq_zero {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {K A : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E} (h : MContDiffAt 1 K z)
    (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) (hA : MContDiffAt 1 A z) (hu : IsUnit (A z).det)
    (hA0 : ∀ η, mdbar A z η = 0) (ht : (A z).toBlocks₂₁ = 0) (ξ η : E) :
    extTrace (fun x => chg (A x) (K x)) z ξ η = kappa *
      ((secondForm K z ξ + (mdel A z ξ).toBlocks₂₁ * (A z).toBlocks₁₁⁻¹) *
        adj (subGram (K z)) (quotGram (K z))
          (secondForm K z η + (mdel A z η).toBlocks₂₁ * (A z).toBlocks₁₁⁻¹)).trace := by sorry
