-- Prove2me | Theorems.hex_62.hex_c1.Thm_GlobalTheory_GO_PlWitt_exists_wittHom
-- name    : GlobalTheory.GO.PlWitt.exists_wittHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:05:57.332048+00:00
-- url     : https://prove2.me/theorems/62c12ea4-e177-54bf-86c9-67c243f22e25
-- title:
--   Pl Witt: exists witt Hom
-- statement:
--   The Pl Witt construction uses the exists witt Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L57-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L57-L92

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
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GO.PlWitt.exists_wittHom (p : ℕ) [Fact p.Prime] (Q : HeightOneSpectrum (𝓞 E)) (hp : (p : 𝓞 E) ∈ Q.asIdeal)
    [Algebra.IsUnramifiedAt ℤ Q.asIdeal] :
    ∃ (n : ℕ) (g : 𝓞 E →+* WittVector p (GaloisField p n)), n ≠ 0 ∧
      Function.Surjective (fun x => WittVector.constantCoeff (g x)) ∧
      ∀ x, x ∈ Q.asIdeal ↔ WittVector.constantCoeff (g x) = 0 := by sorry
