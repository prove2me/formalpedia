-- Prove2me | Theorems.hex_a0.hex_1d.Thm_GlobalTheory_GO_PlWitt_exists_res
-- name    : GlobalTheory.GO.PlWitt.exists_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:29.075594+00:00
-- url     : https://prove2.me/theorems/a01d495c-4cde-53e1-a74f-06c337a4f13d
-- title:
--   Pl Witt: exists res
-- statement:
--   The Pl Witt construction uses the exists res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L276-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L276-L282

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
variable {ι : Qn p n →+* Kf} {j : Wn p n →+* O}
omit [IsFractionRing O Kf] [Algebra O Kf]

theorem GlobalTheory.GO.PlWitt.exists_res (hO : (p : O) ∈ maximalIdeal O) (j : Wn p n →+* O) :
    ∃ a : GaloisField p n →+* ResidueField O, ∀ x, a (WittVector.constantCoeff x) = residue O (j x) := by sorry
