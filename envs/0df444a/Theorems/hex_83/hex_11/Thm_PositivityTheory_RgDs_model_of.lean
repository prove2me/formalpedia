-- Prove2me | Theorems.hex_83.hex_11.Thm_PositivityTheory_RgDs_model_of
-- name    : PositivityTheory.RgDs.model_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:09:27.422087+00:00
-- url     : https://prove2.me/theorems/83113632-d874-596d-8da6-912aa5a0bfe2
-- title:
--   Rg Ds: model of
-- statement:
--   The Rg Ds construction uses the model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/Development.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/Development.lean#L15-L25

import Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_06.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_Development
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgDs.model_of (hL : ExplicitFunctionSquareIntegrable) (hK : Key) (hH : Hilb) {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (hl : Formalism.QuantumDeterminants.IsHCParam lam) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsDS ε lam σ ∧
        ∀ (η : Fin n → ℝ) (S : Submodule ℂ H), Formalism.MainNotions.S.IsKTypeOf ε σ η S → InCone (lowK ε lam) η := by sorry
