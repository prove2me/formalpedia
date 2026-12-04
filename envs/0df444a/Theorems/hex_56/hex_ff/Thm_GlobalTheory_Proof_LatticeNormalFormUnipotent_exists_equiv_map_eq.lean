-- Prove2me | Theorems.hex_56.hex_ff.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_equiv_map_eq
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_equiv_map_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:35.446654+00:00
-- url     : https://prove2.me/theorems/56ffc642-954a-5fa7-87a4-92f59720b9e4
-- title:
--   Lattice Normal Form Unipotent: exists equiv map eq
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists equiv map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L24-L35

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
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_equiv_map_eq (M L : Submodule O Y) [Submodule.IsLattice F M] [Submodule.IsLattice F L] :
    ∃ γ : Y ≃ₗ[F] Y, M.map (γ.toLinearMap.restrictScalars O) = L := by sorry
