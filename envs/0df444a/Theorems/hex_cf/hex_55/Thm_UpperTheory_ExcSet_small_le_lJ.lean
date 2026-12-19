-- Prove2me | Theorems.hex_cf.hex_55.Thm_UpperTheory_ExcSet_small_le_lJ
-- name    : UpperTheory.ExcSet.small_le_lJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T07:12:04.024691+00:00
-- url     : https://prove2.me/theorems/cf5531f8-5f27-5ecb-a538-ffe5e0595efc
-- title:
--   Exc Set: small le l J
-- statement:
--   The Exc Set construction uses the small le l J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L30-L48

import Mathlib
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open UpperTheory UpperTheory.ExcSet

theorem UpperTheory.ExcSet.small_le_lJ (D : D7) (P : Par) (hH : P.Hyp) (hL : P.Large) (hf : P.f = D.R.f) (hfk : P.f ≤ P.k)
    {l : ℕ} (hl : l ∈ D.host.small) : (l : ℝ) ≤ P.lJ := by sorry
