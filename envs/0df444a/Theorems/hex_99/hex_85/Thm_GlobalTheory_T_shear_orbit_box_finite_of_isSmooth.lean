-- Prove2me | Theorems.hex_99.hex_85.Thm_GlobalTheory_T_shear_orbit_box_finite_of_isSmooth
-- name    : GlobalTheory.T.shear_orbit_box_finite_of_isSmooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:26.640137+00:00
-- url     : https://prove2.me/theorems/99851d18-892b-57a8-8278-eb1869f06627
-- title:
--   T: shear orbit box finite of is Smooth
-- statement:
--   The T construction uses the shear orbit box finite of is Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearOrbitFiniteStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearOrbitFiniteStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b0.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFinite
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_65.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.shear_orbit_box_finite_of_isSmooth : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (T : Representation ℂ (Mir k (n + 1)) V), IsSmooth T → ∀ (v : V) (r : kˣ), valuation k (r : k) < 1 → ((fun b => T (levi k (n + 1) (shearGL n b)) v) '' (box (n + 1) r : Set (Fin (n + 1) → k))).Finite := by sorry
