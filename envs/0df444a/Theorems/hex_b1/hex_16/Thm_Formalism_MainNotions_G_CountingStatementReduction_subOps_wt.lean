-- Prove2me | Theorems.hex_b1.hex_16.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_wt
-- name    : Formalism.MainNotions.G.CountingStatementReduction.subOps_wt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:09.89313+00:00
-- url     : https://prove2.me/theorems/b116558a-7f8b-532b-b5cf-ebba589df26a
-- title:
--   Counting Statement Reduction: sub Ops wt
-- statement:
--   The Counting Statement Reduction construction uses the sub Ops wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1059-L1070
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1059-L1070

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
variable {K : Type} [Field K] {N r n : ℕ}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.subOps_wt [CharZero K] (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r) (mu : Fin n → ℤ)
    (F : MvPolynomial (Fin N × Fin r) K) (hF : F ∈ weightSp (subOps K Lt S φ) mu) (m : Fin N × Fin r →₀ ℕ)
    (hm : m ∈ F.support) : (wtS Lt S m) ∘ φ = mu := by sorry
