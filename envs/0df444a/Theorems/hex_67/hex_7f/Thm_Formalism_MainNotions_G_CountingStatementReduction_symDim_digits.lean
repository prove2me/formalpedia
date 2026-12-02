-- Prove2me | Theorems.hex_67.hex_7f.Thm_Formalism_MainNotions_G_CountingStatementReduction_symDim_digits
-- name    : Formalism.MainNotions.G.CountingStatementReduction.symDim_digits
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:14.261904+00:00
-- url     : https://prove2.me/theorems/677fb704-af85-5d6f-8399-ccf895e32ab8
-- title:
--   Counting Statement Reduction: sym Dim digits
-- statement:
--   The Counting Statement Reduction construction uses the sym Dim digits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3289-L3297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3289-L3297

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

theorem Formalism.MainNotions.G.CountingStatementReduction.symDim_digits (r a P : ℕ) (hP : 0 < P) :
    ∑ ρ ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range P),
      (if (∑ c, ρ c ≤ a ∧ P ∣ a - ∑ c, ρ c) then Formalism.MainNotions.ColumnSystems.symDim (r + 1) (((a - ∑ c, ρ c) / P : ℕ) : ℤ) else 0) =
      Formalism.MainNotions.ColumnSystems.symDim (r + 1) (a : ℤ) := by sorry
