-- Prove2me | Theorems.hex_53.hex_c0.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_isLat_intVec
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.isLat_intVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:53:39.49661+00:00
-- url     : https://prove2.me/theorems/53c0907f-abd4-58d7-9d35-8577b3711211
-- title:
--   HS: is Lat int Vec
-- statement:
--   The HS construction uses the is Lat int Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLatIntVec.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLatIntVec.lean#L52-L77

import Mathlib
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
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
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
variable (K : Type) [Field K] [NumberField K]
variable {K}

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.isLat_intVec (m : ℕ) : IsLat (intVec K m) := by sorry
