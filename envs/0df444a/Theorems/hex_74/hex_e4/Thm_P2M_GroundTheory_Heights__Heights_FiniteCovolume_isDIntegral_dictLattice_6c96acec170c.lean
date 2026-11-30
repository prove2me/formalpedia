-- Prove2me | Theorems.hex_74.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isDIntegral_dictLattice_6c96acec170c
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isDIntegral_dictLattice_6c96acec170c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:31.957698+00:00
-- url     : https://prove2.me/theorems/74e49b13-3498-51ba-86d0-1c3c96989535
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is DIntegral dict Lattice 6c96acec170c: P2 M Ground Theory Heights  Heights Finite Covolume is DIntegral dict Lattice 6c96acec170c
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is DIntegral dict Lattice 6c96acec170c construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is DIntegral dict Lattice 6c96acec170c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L68-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L68-L188

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isDIntegral_dictLattice_6c96acec170c {d : ℤ} (hd0 : d ≠ 0)
    (hd : ∀ (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) (x y : ι → F ⊗[F] E),
      x ∈ coreLattice b (gram h.toSesq v) g → y ∈ coreLattice b (gram h.toSesq v) g →
        IsIntegral ℤ ((d : E) * pairE (gram h.toSesq v) x y))
    {m : ℤ} (hm0 : m ≠ 0)
    (hm : ∀ (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) (y : ι → F ⊗[F] E),
      (∀ x ∈ coreLattice b (gram h.toSesq v) g, IsIntegral ℤ (pairE (gram h.toSesq v) y x)) →
        (m : F) • y ∈ coreLattice b (gram h.toSesq v) g)
    (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) :
    IsDIntegral h ((m * d * d).natAbs ^ finrank ℤ (ι × κ → 𝓞 F)) (dictLattice b h v d g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isDIntegral_dictLattice» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isDIntegral_dictLattice_6c96acec170c
