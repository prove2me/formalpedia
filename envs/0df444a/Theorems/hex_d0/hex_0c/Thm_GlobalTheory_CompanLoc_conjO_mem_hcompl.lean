-- Prove2me | Theorems.hex_d0.hex_0c.Thm_GlobalTheory_CompanLoc_conjO_mem_hcompl
-- name    : GlobalTheory.CompanLoc.conjO_mem_hcompl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:24.94257+00:00
-- url     : https://prove2.me/theorems/d00cde8e-62f8-5af1-868d-6afa3b73f12f
-- title:
--   Compan Loc: conj O mem hcompl
-- statement:
--   The Compan Loc construction uses the conj O mem hcompl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L29-L44

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.CompanLoc.conjO_mem_hcompl (Q : Ideal (𝓞 E)) {s : 𝓞 E} (hs : s ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) Q) :
    conjO s ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) Q := by sorry
