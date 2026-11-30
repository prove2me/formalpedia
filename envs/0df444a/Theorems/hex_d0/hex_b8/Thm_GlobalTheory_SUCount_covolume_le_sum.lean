-- Prove2me | Theorems.hex_d0.hex_b8.Thm_GlobalTheory_SUCount_covolume_le_sum
-- name    : GlobalTheory.SUCount.covolume_le_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:36:50.647128+00:00
-- url     : https://prove2.me/theorems/d0b849eb-baf6-5bb1-8b08-16104e5b1dda
-- title:
--   SUCount: covolume le sum
-- statement:
--   The SUCount construction uses the covolume le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SignatureUnitaryLatticeFamily.lean#L206-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SignatureUnitaryLatticeFamily.lean#L206-L281

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open Classical

theorem GlobalTheory.SUCount.covolume_le_sum {Ψ : Finset (E →+* ℂ)} {G : Matrix (Fin r) (Fin r) E} {L : Set (Fin r → E)} {M : ℕ}
    (μ : Measure (realSU Ψ G)) [μ.IsMulLeftInvariant]
    (A : Finset (Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)))
    (hA : ∀ g, IsKM (IsCMField.complexConj E) G L 1 g → g.det = 1 → ∃ a ∈ A,
      IsKM (IsCMField.complexConj E) G L 1 a ∧ a.det = 1 ∧
        ∃ k, IsKM (IsCMField.complexConj E) G L M k ∧ g = a * k)
    {s t : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)} (hs : IsSA G s) (ht : IsSA G t)
    (hts : SEquiv G L 1 t s) (Δ : Subgroup (GL (Fin r) E))
    (hΔ : ∀ δ ∈ ratSU G, IsKM (IsCMField.complexConj E) G L M
      (s⁻¹ * ratM (maximalRealSubfield E) (δ : Matrix (Fin r) (Fin r) E) * s) → δ ∈ Δ)
    {D : Set (realSU Ψ G)} (hD : MeasurableSet D)
    (hc : ∀ x, ∃ g : inReal Ψ G (ratStab G L t), g • x ∈ D) :
    covolume (inReal Ψ G Δ) (realSU Ψ G) μ ≤ ∑ _a ∈ A.filter (fun a => SEquiv G L M (t * a) s), μ D := by sorry
