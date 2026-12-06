-- Prove2me | Theorems.hex_97.hex_54.Thm_GlobalTheory_HodgeTateEigenRank_exists_smul_mem_of_mem_span
-- name    : GlobalTheory.HodgeTateEigenRank.exists_smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:11.36884+00:00
-- url     : https://prove2.me/theorems/97546f51-e001-59ac-b867-cec50720805c
-- title:
--   Hodge Tate Eigen Rank: exists smul mem of mem span
-- statement:
--   The Hodge Tate Eigen Rank construction uses the exists smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFinrankOfCokernel.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFinrankOfCokernel.lean#L21-L41

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernel
import Theorems.hex_85.hex_7d.Thm_ReciprocityTheory_PGsh_L2_SecondCohomologyLattice_exists_smul_mem_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HodgeTateEigenRank
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]

theorem GlobalTheory.HodgeTateEigenRank.exists_smul_mem_of_mem_span (N : Submodule O V) {x : V}
    (hx : x ∈ Submodule.span C (N : Set V)) : ∃ s : O, s ≠ 0 ∧ s • x ∈ N := by sorry
