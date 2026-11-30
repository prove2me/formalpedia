-- Prove2me | Theorems.hex_b9.hex_ce.Thm_Formalism_MainNotions_G_CountingStatementReduction_kap_num
-- name    : Formalism.MainNotions.G.CountingStatementReduction.kap_num
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:32:06.201743+00:00
-- url     : https://prove2.me/theorems/b9cee325-c892-5005-841f-ac3cafcc7b1f
-- title:
--   Counting Statement Reduction: kap num
-- statement:
--   The Counting Statement Reduction construction uses the kap num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1766-L1771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1766-L1771

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_dd.hex_77.Thm_Formalism_InvariantFactorPaths_MC_kap_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.kap_num (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1)
    (hCE2 : 0 ≤ CE2) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (LL : ChainLetters (2 * X.s + 1))
    (hLL : X.BlockLetters C0 CE1 CE2 LL) (n : ℕ) (hn : n ≤ X.r) (S : Set (Fin (2 * X.s + 1))) :
    N0 n * Nat.log X.p (2 * degIn LL.deg S + n - 1) ≤ ⌈kappaOneExponent X.p X.L.a X.r⌉₊ := by sorry
