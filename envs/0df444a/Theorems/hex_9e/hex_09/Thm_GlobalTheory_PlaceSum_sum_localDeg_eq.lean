-- Prove2me | Theorems.hex_9e.hex_09.Thm_GlobalTheory_PlaceSum_sum_localDeg_eq
-- name    : GlobalTheory.PlaceSum.sum_localDeg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:54:55.510046+00:00
-- url     : https://prove2.me/theorems/9e09c565-66c1-5edd-8752-0fe5cfff0451
-- title:
--   Place Sum: sum local Deg eq
-- statement:
--   The Place Sum construction uses the sum local Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L59-L74

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.PlaceSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PlaceSum.sum_localDeg_eq {p : ℕ} (hp : p.Prime) :
    ∑ v ∈ (finite_mulSupport_adicAbv_natCast (F := F) hp).toFinset,
      -Real.log (HeightOneSpectrum.adicAbv F v (p : F)) / Real.log p = (Module.finrank ℚ F : ℝ) := by sorry
