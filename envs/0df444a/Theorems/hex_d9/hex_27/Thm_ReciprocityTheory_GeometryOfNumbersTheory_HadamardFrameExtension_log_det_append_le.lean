-- Prove2me | Theorems.hex_d9.hex_27.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_log_det_append_le
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.log_det_append_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:02:28.81795+00:00
-- url     : https://prove2.me/theorems/d927defc-1626-414a-b3a7-b1992c0de2b2
-- title:
--   Hadamard Frame Extension: log det append le
-- statement:
--   The Hadamard Frame Extension construction uses the log det append le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/HadStA.lean#L173-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/HadStA.lean#L173-L217

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.log_det_append_le (h' : HermFam K V') (h : HermFam K V) (α : V' →ₗ[K] V)
    (hα : Function.Injective α) (σ : K →+* ℂ) (A l : ℝ) (hA : 0 < A) (hl : 0 < l) {a m : ℕ}
    (v : Fin a → V') (hv : LinearIndependent K v) (w' : Fin m → V)
    (hu : LinearIndependent K (Fin.append (fun i => α (v i)) w'))
    (hnorm : (((A : ℂ) ^ 2) • h'.gram σ v - h.gram σ (fun i => α (v i))).PosSemidef)
    (hwl : ∀ j, h.nrm σ (w' j) ≤ l) :
    Real.log (h.gram σ (Fin.append (fun i => α (v i)) w')).det.re ≤
      2 * a * Real.log A + Real.log (h'.gram σ v).det.re + 2 * m * Real.log l := by sorry
