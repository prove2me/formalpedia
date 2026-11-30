-- Prove2me | Theorems.hex_9c.hex_36.Thm_Formalism_MainNotions_BridgeLemma_theorem_K2_of_pair_bounds
-- name    : Formalism.MainNotions.BridgeLemma.theorem_K2_of_pair_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:58.049144+00:00
-- url     : https://prove2.me/theorems/9c36f68f-1449-5cef-84c0-13f1db304110
-- title:
--   Bridge Lemma: theorem K2 of pair bounds
-- statement:
--   The Bridge Lemma construction uses the theorem K2 of pair bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L408-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L408-L414

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Cnt
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.BridgeLemma.theorem_K2_of_pair_bounds (D : D7) (large₂ : SizeData₂ D) (X : TermTie D) (Gv : GaugeVol D)
    (C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM : ℝ)
    (hB : NonGenericAndKTwoTheorems.admitted D large₂ X Gv C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM →
      NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0 → (∀ u, TheoremK2PairBound D u) ∧ RelevantZeroTermsVanish D) :
    NonGenericAndKTwoTheorems.NonIdentityTermSummabilityOfAdmissible D large₂ X Gv C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM := by sorry
