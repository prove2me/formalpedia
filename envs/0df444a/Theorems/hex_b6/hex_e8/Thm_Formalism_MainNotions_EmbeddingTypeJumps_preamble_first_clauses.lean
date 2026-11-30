-- Prove2me | Theorems.hex_b6.hex_e8.Thm_Formalism_MainNotions_EmbeddingTypeJumps_preamble_first_clauses
-- name    : Formalism.MainNotions.EmbeddingTypeJumps.preamble_first_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:25:45.589089+00:00
-- url     : https://prove2.me/theorems/b6e894cb-c44c-5d5e-bdaa-c732f2c22f75
-- title:
--   Embedding Type Jumps: preamble first clauses
-- statement:
--   The Embedding Type Jumps construction uses the preamble first clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L148-L155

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

theorem Formalism.MainNotions.EmbeddingTypeJumps.preamble_first_clauses (D : D7) (i : D.nd.Loc) (hl : D.nd.l i = D.host.q ∨ D.nd.l i = D.host.d)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    (∃ y : Formalism.BasicNotions.Loc.Om (D.nd.l i), y ^ 2 = -(D.nd.l i : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ∧
      (D.nbr i w hw).Kw.1 = Formalism.BasicNotions.Loc.K0 (D.nbr i w hw).Kw ⊔
        IntermediateField.adjoin ℚ_[D.nd.l i] {y}) ∧
    (D.nbr i w hw).Kw.1 ≤ Formalism.BasicNotions.Loc.Ks (D.nbr i w hw).Kw 1 := by sorry
