-- Prove2me | Theorems.hex_a4.hex_80.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_finiteDimensional_of_isLattice
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.finiteDimensional_of_isLattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:51.832161+00:00
-- url     : https://prove2.me/theorems/a480a617-5dc7-59ff-94b9-2e1c80713893
-- title:
--   Lattice Normal Form Unipotent: finite Dimensional of is Lattice
-- statement:
--   The Lattice Normal Form Unipotent construction uses the finite Dimensional of is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L230-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L230-L234

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.finiteDimensional_of_isLattice (Λ : Submodule O Y) [hΛ : Submodule.IsLattice F Λ] :
    FiniteDimensional F Y := by sorry
