-- Prove2me | Theorems.hex_d5.hex_57.Thm_Formalism_MainNotions_G_CountingStatementReduction_double_count
-- name    : Formalism.MainNotions.G.CountingStatementReduction.double_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:45.593102+00:00
-- url     : https://prove2.me/theorems/d55764f7-0c90-5087-9f0a-4d93d9416e38
-- title:
--   Counting Statement Reduction: double count
-- statement:
--   The Counting Statement Reduction construction uses the double count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2766-L2836
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2766-L2836

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
open Classical
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.double_count {α δ : Type*} (A : Finset α) (Dl : Finset δ) (rel : δ → α → Prop)
    (n rk m : δ → α → ℝ) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hn : ∀ d ∈ Dl, ∀ a ∈ A, 0 ≤ n d a) (hm : ∀ d ∈ Dl, ∀ a ∈ A, 0 ≤ m d a)
    (hrk : ∀ d ∈ Dl, ∀ a ∈ A, rel d a → m d a / 2 ≤ rk d a)
    (hC5 : ∀ d ∈ Dl, ∑ a ∈ A.filter (rel d), n d a ≤ ε * ∑ a ∈ A.filter (rel d), m d a)
    (hFlat : ∀ a ∈ A, ∀ a' ∈ A, ∑ d ∈ Dl.filter (fun d => rel d a), m d a ≤
      K * ∑ d ∈ Dl.filter (fun d => rel d a'), m d a') :
    ∑ a ∈ A, (∑ d ∈ Dl.filter (fun d => rel d a), n d a) / (∑ d ∈ Dl.filter (fun d => rel d a), rk d a) ≤
      2 * ε * K * A.card := by sorry
