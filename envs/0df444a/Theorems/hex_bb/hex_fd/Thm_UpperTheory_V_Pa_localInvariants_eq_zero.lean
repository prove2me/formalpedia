-- Prove2me | Theorems.hex_bb.hex_fd.Thm_UpperTheory_V_Pa_localInvariants_eq_zero
-- name    : UpperTheory.V.Pa.localInvariants_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:10.889399+00:00
-- url     : https://prove2.me/theorems/bbfd94ea-1fcc-5c0a-aa82-5bb8cd5f0101
-- title:
--   Pa: local Invariants eq zero
-- statement:
--   The Pa construction uses the local Invariants eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LowerEntriesZeroOfCommutingTriangular.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LowerEntriesZeroOfCommutingTriangular.lean#L53-L73

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_77.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OddDiag
import Definitions.hex_0e.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangularMul
import Definitions.hex_51.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LowerEntriesZeroOfCommutingTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.localInvariants_eq_zero :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n), ∀ (v : L.Vl) (Y : Matrix (Fin n) (Fin n) x.Fr), (∀ g i j, j < i → (x.wiX x.Fr v * dY G0.frame (x.ρX x.Fr) Y (G0.φ v g) * x.wX x.Fr v) i j = 0) → ∀ i j, j < i → (x.wiX x.Fr v * Y * x.wX x.Fr v) i j = 0 := by sorry
