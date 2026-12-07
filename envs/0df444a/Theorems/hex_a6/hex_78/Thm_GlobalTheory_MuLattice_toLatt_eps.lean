-- Prove2me | Theorems.hex_a6.hex_78.Thm_GlobalTheory_MuLattice_toLatt_eps
-- name    : GlobalTheory.MuLattice.toLatt_eps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:56.526136+00:00
-- url     : https://prove2.me/theorems/a6785af8-ef1b-5124-8f6c-dd293546c593
-- title:
--   Mu Lattice: to Latt eps
-- statement:
--   The Mu Lattice construction uses the to Latt eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeMuPInfinityFreeRankOne.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeMuPInfinityFreeRankOne.lean#L45-L48

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfTeichmullerMinusOneDvdOfGhostComponentsZeroStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfGhostThetaFrobIterValuesXiMuPadicStatement
import Definitions.hex_6b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfIsDomainMuNeZero
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeMuPInfinityFreeRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.MuLattice
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] {ε : PreTilt O p}

theorem GlobalTheory.MuLattice.toLatt_eps (hε : IsPrimitiveSystem ε) (hμ : ∀ n, ghost p O n (Sandwich.mu ε) = 0)
    (a : Ainf p O) : (toLatt hε hμ a).1 (epsTate hε) = Sandwich.mu ε * a := by sorry
