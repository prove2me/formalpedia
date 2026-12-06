-- Prove2me | Theorems.hex_51.hex_8d.Thm_GlobalTheory_HodgeTateEigenRank_finrank_span_range
-- name    : GlobalTheory.HodgeTateEigenRank.finrank_span_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:53.906525+00:00
-- url     : https://prove2.me/theorems/518d38e7-597e-5d12-bd05-4d1fdb961d85
-- title:
--   Hodge Tate Eigen Rank: finrank span range
-- statement:
--   The Hodge Tate Eigen Rank construction uses the finrank span range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFinrankOfCokernel.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFinrankOfCokernel.lean#L43-L53

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernel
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

theorem GlobalTheory.HodgeTateEigenRank.finrank_span_range {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M]
    [Module.Finite O M] (B : M →ₗ[O] V) (hB : Function.Injective B) :
    Module.finrank C (Submodule.span C (Set.range B)) = Module.finrank O M := by sorry
