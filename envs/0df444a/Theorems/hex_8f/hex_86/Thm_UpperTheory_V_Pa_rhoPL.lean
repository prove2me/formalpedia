-- Prove2me | Theorems.hex_8f.hex_86.Thm_UpperTheory_V_Pa_rhoPL
-- name    : UpperTheory.V.Pa.rhoPL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:08.949601+00:00
-- url     : https://prove2.me/theorems/8f86d505-1034-5d0f-8baa-45f8d9827452
-- title:
--   Pa: rho PL
-- statement:
--   The Pa construction uses the rho PL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/UnipPow.lean#L59-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/UnipPow.lean#L59-L122

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_02.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_UnipPow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.rhoPL :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (n : ℕ) (x : NP F n) (H : OpenNormalSubgroup F.Γ), (∀ g ∈ H, ∃ h : F.η g = 1, ((mat x.ρ ⟨g, h⟩).map (PowerSeries.constantCoeff : x.A →+* x.K)).charpoly = (Polynomial.X - 1) ^ n) → ∀ g : F.G₀, (g : F.Γ) ∈ PL l H.toSubgroup → x.ρ g = 1 := by sorry
