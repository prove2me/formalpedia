-- Prove2me | Theorems.hex_88.hex_0d.Thm_GlobalTheory_UnitaryBases_isSDLat_smulLat
-- name    : GlobalTheory.UnitaryBases.isSDLat_smulLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:16:09.441229+00:00
-- url     : https://prove2.me/theorems/880d28b2-e82f-5703-9b76-283a55736189
-- title:
--   Unitary Bases: is SDLat smul Lat
-- statement:
--   The Unitary Bases construction uses the is SDLat smul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormNatCastCoprime.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormNatCastCoprime.lean#L39-L57

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_1b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormNatCastCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetsPairing
noncomputable section
open GlobalTheory GlobalTheory.UnitaryBases
variable {E : Type} [Field E] [StarRing E] {N : ℕ}
variable [NumberField E]

theorem GlobalTheory.UnitaryBases.isSDLat_smulLat (γ : Matrix.unitaryGroup (Fin N) E) {L : Submodule (𝓞 E) (Fin N → E)} (hL : IsSDLat E N L) :
    IsSDLat E N (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) E) L) := by sorry
