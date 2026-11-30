-- Prove2me | Theorems.hex_b4.hex_32.Thm_Formalism_HC_HostRaw_adjoin_thM
-- name    : Formalism.HC.HostRaw.adjoin_thM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T20:59:21.864862+00:00
-- url     : https://prove2.me/theorems/b432a06d-79bd-453e-a43a-85e2a4b0ce3a
-- title:
--   Host Raw: adjoin th M
-- statement:
--   The Host Raw construction uses the adjoin th M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/CycImage.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/CycImage.lean#L93-L93

import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_35.hex_bb.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycGrp
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.HC Formalism.HC.HostRaw
open Formalism.FrobeniusOrbits Formalism.HC.Der
variable {φ : Frame} (H : HostRaw φ)

theorem Formalism.HC.HostRaw.adjoin_thM (m : ℕ) : ℚ⟮H.thM m⟯ = fixedField (H.congrGal m) := by sorry
