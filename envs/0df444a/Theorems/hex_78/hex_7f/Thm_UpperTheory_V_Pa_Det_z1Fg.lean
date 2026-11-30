-- Prove2me | Theorems.hex_78.hex_7f.Thm_UpperTheory_V_Pa_Det_z1Fg
-- name    : UpperTheory.V.Pa.Det.z1Fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:16:01.924974+00:00
-- url     : https://prove2.me/theorems/787fa991-e402-54a3-bf23-b0edd1b8f621
-- title:
--   Det: z1 Fg
-- statement:
--   The Det construction uses the z1 Fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/MemPowSmul.lean#L64-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/MemPowSmul.lean#L64-L196

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_0d.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_LocallyConstantCocyclesFiniteOfPhi
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_bb.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_MemPowSmul
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.z1Fg :
    ∀ (l : ℕ) [Fact l.Prime] {K G M : Type} [Field K] [Finite K] [CharP K l] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [AddCommGroup M] [Module (PowerSeries K) M] [Module.Free (PowerSeries K) M] [Module.Finite (PowerSeries K) M] (ρ : G →* Module.End (PowerSeries K) M) (Z : Submodule (PowerSeries K) (G → M)), PhiCond G l → (∀ (N : ℕ) m, IsLocallyConstant fun g => (Ideal.span {(PowerSeries.X : PowerSeries K)} ^ N • (⊤ : Submodule (PowerSeries K) M)).mkQ (ρ g m)) → (∀ z ∈ Z, (∀ N : ℕ, IsLocallyConstant fun g => (Ideal.span {(PowerSeries.X : PowerSeries K)} ^ N • (⊤ : Submodule (PowerSeries K) M)).mkQ (z g)) ∧ ∀ g h, z (g * h) = z g + ρ g (z h)) → Z.FG := by sorry
