-- Prove2me | Theorems.hex_ca.hex_55.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_TorCard_map_hd_ne_bot
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.map_hd_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:03:59.422499+00:00
-- url     : https://prove2.me/theorems/ca55a2ec-4528-58dd-91b1-226cc0f520ab
-- title:
--   Tor Card: map hd ne bot
-- statement:
--   The Tor Card construction uses the map hd ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L249-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L249-L260

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_99.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.map_hd_ne_bot {m : ℕ} {L : Submodule (𝓞 K) (Fin (m + 1) → K)} (hL : IsLat L) :
    L.map (hd K m) ≠ ⊥ := by sorry
