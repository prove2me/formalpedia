-- Prove2me | Theorems.hex_ad.hex_ba.Thm_GlobalTheory_DeepLevel_norm_le_iff_dvd
-- name    : GlobalTheory.DeepLevel.norm_le_iff_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:50:40.182716+00:00
-- url     : https://prove2.me/theorems/adba7a6f-b525-56d4-b980-31ee60f955a5
-- title:
--   Deep Level: norm le iff dvd
-- statement:
--   The Deep Level construction uses the norm le iff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimePowMulDeepCongruenceLevel.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimePowMulDeepCongruenceLevel.lean#L49-L84

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_3c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimePowMulDeepCongruenceLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.DeepLevel
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.DeepLevel.norm_le_iff_dvd (c : Coef l) (x : c.O) (k : ℕ) :
    ‖(x : PadicAlgCl l)‖ ≤ ‖((l : ℕ) : PadicAlgCl l) ^ k‖ ↔ ((l : ℕ) : c.O) ^ k ∣ x := by sorry
