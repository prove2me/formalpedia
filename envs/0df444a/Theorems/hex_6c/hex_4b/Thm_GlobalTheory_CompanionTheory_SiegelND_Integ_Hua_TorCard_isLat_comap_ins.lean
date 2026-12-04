-- Prove2me | Theorems.hex_6c.hex_4b.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_TorCard_isLat_comap_ins
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.isLat_comap_ins
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:04:17.725486+00:00
-- url     : https://prove2.me/theorems/6c4b0e1e-73c6-52b6-80d7-ef801b0925aa
-- title:
--   Tor Card: is Lat comap ins
-- statement:
--   The Tor Card construction uses the is Lat comap ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L228-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L228-L247

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_99.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPow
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

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.isLat_comap_ins {m : ℕ} {L : Submodule (𝓞 K) (Fin (m + 1) → K)} (hL : IsLat L) :
    IsLat (L.comap (ins K m)) := by sorry
