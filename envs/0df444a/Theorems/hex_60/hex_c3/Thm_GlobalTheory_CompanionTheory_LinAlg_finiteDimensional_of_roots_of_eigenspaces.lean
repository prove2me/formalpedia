-- Prove2me | Theorems.hex_60.hex_c3.Thm_GlobalTheory_CompanionTheory_LinAlg_finiteDimensional_of_roots_of_eigenspaces
-- name    : GlobalTheory.CompanionTheory.LinAlg.finiteDimensional_of_roots_of_eigenspaces
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:23:28.811523+00:00
-- url     : https://prove2.me/theorems/60c391c9-7a3d-537f-8202-0b2928beb5ba
-- title:
--   Lin Alg: finite Dimensional of roots of eigenspaces
-- statement:
--   The Lin Alg construction uses the finite Dimensional of roots of eigenspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimOfAnnihilatingPolyEigenspaces.lean#L10-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimOfAnnihilatingPolyEigenspaces.lean#L10-L65

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_7f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimOfAnnihilatingPolyEigenspaces
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinAlg
open Polynomial

theorem GlobalTheory.CompanionTheory.LinAlg.finiteDimensional_of_roots_of_eigenspaces {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ M) (s : Multiset ℂ) :
    ∀ V : Submodule ℂ M, (∀ v ∈ V, T v ∈ V) →
      (∀ v ∈ V, aeval T ((s.map fun a => (X - C a : ℂ[X])).prod) v = 0) →
      (∀ c : ℂ, FiniteDimensional ℂ (Submodule.span ℂ {v | v ∈ V ∧ T v = c • v})) →
      FiniteDimensional ℂ V := by sorry
