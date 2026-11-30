-- Prove2me | Theorems.hex_d1.hex_76.Thm_Formalism_MainNotions_EmbeddingTypeJumps_local_pre
-- name    : Formalism.MainNotions.EmbeddingTypeJumps.local_pre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:03.498124+00:00
-- url     : https://prove2.me/theorems/d176145f-1c7c-4d39-b90b-c25b5f0ac692
-- title:
--   Embedding Type Jumps: local pre
-- statement:
--   The Embedding Type Jumps construction uses the local pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L91-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L91-L144

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
open Formalism.BasicNotions.Loc Polynomial UpperTheory.InertGen
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)

theorem Formalism.MainNotions.EmbeddingTypeJumps.local_pre (hl : l = H.q ∨ l = H.d) (Kw : FinExt l) (hE : ∀ x : H.E, J x ∈ Kw.1)
    (hdense : (Kw.1 : Set (Om l)) ⊆ closure (Set.range J)) :
    (∃ y : Om l, y ^ 2 = -(l : Om l) ∧
      Kw.1 = K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y}) ∧ Kw.1 ≤ Ks Kw 1 := by sorry
