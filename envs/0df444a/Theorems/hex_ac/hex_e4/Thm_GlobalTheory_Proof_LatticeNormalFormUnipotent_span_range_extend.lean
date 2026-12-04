-- Prove2me | Theorems.hex_ac.hex_e4.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_span_range_extend
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.span_range_extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:12.980394+00:00
-- url     : https://prove2.me/theorems/ace4d88a-c952-559a-b107-cff686d4b047
-- title:
--   Lattice Normal Form Unipotent: span range extend
-- statement:
--   The Lattice Normal Form Unipotent construction uses the span range extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L16-L22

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
omit [IsDiscreteValuationRing O]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.span_range_extend {κ : Type} {L : Submodule O Y} [Submodule.IsLattice F L] (b : Basis κ O L) :
    Submodule.span O (Set.range (b.extendOfIsLattice F)) = L := by sorry
