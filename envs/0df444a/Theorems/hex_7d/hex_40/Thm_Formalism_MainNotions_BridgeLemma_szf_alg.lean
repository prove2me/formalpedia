-- Prove2me | Theorems.hex_7d.hex_40.Thm_Formalism_MainNotions_BridgeLemma_szf_alg
-- name    : Formalism.MainNotions.BridgeLemma.szf_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:56.924797+00:00
-- url     : https://prove2.me/theorems/7d40dbdf-1fa7-5141-93ff-74de742d1286
-- title:
--   Bridge Lemma: szf alg
-- statement:
--   The Bridge Lemma construction uses the szf alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L14-L29

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.szf_alg (κ rd g C A N I : ℝ) (a e n : ℕ) (hκ : 0 < κ) (hrd : 0 < rd) (hg : 0 < g) (hI : 0 < I)
    (h : a + e = n) :
    C * (((κ * rd / g) ^ n)⁻¹ * A) * (C * (κ * rd / g) * N / I) ^ a * (rd ^ e * g) =
      C * (g ^ (n + 1) * ((κ ^ n)⁻¹ * A)) * (C * κ * N / (g * I)) ^ a := by sorry
