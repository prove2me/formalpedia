-- Prove2me | Theorems.hex_75.hex_f8.Thm_GlobalTheory_LargeSplitPrime_surjective_of_conj
-- name    : GlobalTheory.LargeSplitPrime.surjective_of_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:25:42.749333+00:00
-- url     : https://prove2.me/theorems/75f8370a-6829-5895-aa63-ac96c8155ae8
-- title:
--   Large Split Prime: surjective of conj
-- statement:
--   The Large Split Prime construction uses the surjective of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDegreeOneAvoiding.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDegreeOneAvoiding.lean#L20-L36

import Mathlib
import Definitions.hex_c4.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SArith
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmField
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDegreeOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory GlobalTheory.LargeSplitPrime

theorem GlobalTheory.LargeSplitPrime.surjective_of_conj {N : Type} [Field N] [NumberField N] [IsGalois ℚ N] {p : ℕ} (hp : p.Prime)
    (P Q : Ideal (𝓞 N)) [hP : P.IsMaximal] [hQ : Q.IsMaximal] (h1 : (p : 𝓞 N) ∈ P) (h2 : (p : 𝓞 N) ∈ Q)
    (hs : Function.Surjective (Int.castRingHom (𝓞 N ⧸ P))) :
    Function.Surjective (Int.castRingHom (𝓞 N ⧸ Q)) := by sorry
