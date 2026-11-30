-- Prove2me | Theorems.hex_b5.hex_86.Thm_GlobalTheory_T_wedge_lattice_generator
-- name    : GlobalTheory.T.wedge_lattice_generator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:11.776047+00:00
-- url     : https://prove2.me/theorems/b586bdc9-72cb-47de-a0ea-bda497724861
-- title:
--   T: wedge lattice generator
-- statement:
--   The T construction uses the wedge lattice generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGeneratorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGeneratorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_e2.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGeneratorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wedge_lattice_generator : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (r : ℕ) (b : Fin r → E) (p : Cpt ξ), L.IsFrameAt b p → L.wedge r p = Submodule.span (regAt ξ p) {exteriorPower.ιMulti Ω r b} ∧ exteriorPower.ιMulti Ω r b ≠ 0 := by sorry
