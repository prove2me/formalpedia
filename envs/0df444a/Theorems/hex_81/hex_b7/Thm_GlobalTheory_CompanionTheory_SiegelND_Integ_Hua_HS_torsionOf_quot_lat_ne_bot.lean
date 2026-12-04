-- Prove2me | Theorems.hex_81.hex_b7.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_torsionOf_quot_lat_ne_bot
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.torsionOf_quot_lat_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:57.6388+00:00
-- url     : https://prove2.me/theorems/81b71bcc-432a-570a-a46f-0197ee49b6dd
-- title:
--   HS: torsion Of quot lat ne bot
-- statement:
--   The HS construction uses the torsion Of quot lat ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeQuotientTorsionNonzero.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeQuotientTorsionNonzero.lean#L42-L53

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_3d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeQuotientTorsionNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.torsionOf_quot_lat_ne_bot : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ)
    (L : Submodule (𝓞 K) (Fin m → K)), IsLat L →
    ∀ x : (Fin m → K) ⧸ L, Ideal.torsionOf (𝓞 K) ((Fin m → K) ⧸ L) x ≠ ⊥ := by sorry
