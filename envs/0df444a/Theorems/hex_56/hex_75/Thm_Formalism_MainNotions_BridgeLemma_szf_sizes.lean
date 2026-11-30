-- Prove2me | Theorems.hex_56.hex_75.Thm_Formalism_MainNotions_BridgeLemma_szf_sizes
-- name    : Formalism.MainNotions.BridgeLemma.szf_sizes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:01:55.425428+00:00
-- url     : https://prove2.me/theorems/5675bf83-88b7-59f7-8a20-0c4582622373
-- title:
--   Bridge Lemma: szf sizes
-- statement:
--   The Bridge Lemma construction uses the szf sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L392-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L392-L447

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

theorem Formalism.MainNotions.BridgeLemma.szf_sizes {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (n4 n5 : ℕ) (hcT : 0 < cT) (hCl1 : (2 * n4 + 2 * n5 + 4 : ℝ) ≤ Cl) (hCl2 : (n4 + 2 * n5 + 1 : ℝ) ≤ Cl * cT)
    (u u' : D.what₂.Word) :
    ((D.R.k : ℝ) ^ n4) ^ 2 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ^ 4 ≤ (D.s.Del : ℝ) ∧
    (D.R.k : ℝ) ^ n4 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ≤ Real.sqrt (Tr D u * Tr D u') := by sorry
