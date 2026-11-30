-- Prove2me | Theorems.hex_4e.hex_b2.Thm_UpperTheory_GalS_thr_pos
-- name    : UpperTheory.GalS.thr_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:37.770975+00:00
-- url     : https://prove2.me/theorems/4eb2b5e8-beee-4c9a-a65b-a108e52463d3
-- title:
--   Gal S: thr pos
-- statement:
--   The Gal S construction uses the thr pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/Transported.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/Transported.lean#L14-L16

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.thr_pos {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {n : ℕ} : 0 < thr w n := by sorry
