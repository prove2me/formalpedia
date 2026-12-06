-- Prove2me | Theorems.hex_b6.hex_3d.Thm_PositivityTheory_RgUd_CellA_exists_bump
-- name    : PositivityTheory.RgUd.CellA.exists_bump
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:22.247481+00:00
-- url     : https://prove2.me/theorems/b63df9c6-5d7e-5f09-a84f-71a8e8eeddb5
-- title:
--   Cell A: exists bump
-- statement:
--   The Cell A construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/Imports.lean#L62-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/Imports.lean#L62-L176

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosedStatement
import Definitions.hex_de.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixer
import Definitions.hex_27.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Imports
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.OpenBump
open GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA

theorem PositivityTheory.RgUd.CellA.exists_bump (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle) (hψ : Continuous ψ) (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type}
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (hρ : IsSmooth ρ) (v : W) :
    ∃ n : ℕ, 1 ≤ n ∧
      (∀ (l : GL (Fin N) k) (hl : l ∈ unipB k (Fin N)), l ∈ congruenceSubgroup k N n → whitChar ψ N ⟨l, hl⟩ = 1) ∧
      IsCompact ((unipU k d hd ⊓ (congruenceSubgroup k N n).comap
        (MulAut.conj (pm k (wOpen d hd))).toMonoidHom : Subgroup (GL (Fin N) k)) : Set (GL (Fin N) k)) ∧
      (∃ O : Set (GL (Fin N) k), IsOpen O ∧ O ∩ (unipU k d hd : Set (GL (Fin N) k)) =
        ((unipU k d hd ⊓ (congruenceSubgroup k N n).comap
          (MulAut.conj (pm k (wOpen d hd))).toMonoidHom : Subgroup (GL (Fin N) k)) : Set (GL (Fin N) k))) ∧
      ∃ f ∈ openFns d hd ρ,
        (∀ u ∈ (unipU k d hd ⊓ (congruenceSubgroup k N n).comap
          (MulAut.conj (pm k (wOpen d hd))).toMonoidHom : Subgroup (GL (Fin N) k)),
            f.1.1 (pm k (wOpen d hd) * u) = v) ∧
        ∀ u ∈ unipU k d hd, u ∉ (unipU k d hd ⊓ (congruenceSubgroup k N n).comap
          (MulAut.conj (pm k (wOpen d hd))).toMonoidHom : Subgroup (GL (Fin N) k)) →
            f.1.1 (pm k (wOpen d hd) * u) = 0 := by sorry
