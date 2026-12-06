-- Prove2me | Theorems.hex_bd.hex_0a.Thm_GlobalTheory_HTLat_KerPerp_eq_zero_of_forall_dual
-- name    : GlobalTheory.HTLat.KerPerp.eq_zero_of_forall_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:07.02477+00:00
-- url     : https://prove2.me/theorems/bd0a3f1c-93b8-529e-9f15-ad18c9cabde5
-- title:
--   Ker Perp: eq zero of forall dual
-- statement:
--   The Ker Perp construction uses the eq zero of forall dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfForallDual.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfForallDual.lean#L12-L27

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.KerPerp

theorem GlobalTheory.HTLat.KerPerp.eq_zero_of_forall_dual {O C M : Type} [CommRing O] [CommRing C] [Algebra O C]
    [AddCommGroup M] [Module O M] [Module.Free O M] (z : C ⊗[O] M)
    (h : ∀ l : Module.Dual O M, (Algebra.linearMap O C ∘ₗ l).liftBaseChange C z = 0) : z = 0 := by sorry
