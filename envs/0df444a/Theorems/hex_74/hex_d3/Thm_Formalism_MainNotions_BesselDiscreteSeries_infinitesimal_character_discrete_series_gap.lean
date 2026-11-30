-- Prove2me | Theorems.hex_74.hex_d3.Thm_Formalism_MainNotions_BesselDiscreteSeries_infinitesimal_character_discrete_series_gap
-- name    : Formalism.MainNotions.BesselDiscreteSeries.infinitesimal_character_discrete_series_gap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:46:54.550264+00:00
-- url     : https://prove2.me/theorems/74d330eb-c439-55b6-b8f3-fd6c142c52a6
-- title:
--   Bessel Discrete Series: infinitesimal character discrete series gap
-- statement:
--   The Bessel Discrete Series construction uses the infinitesimal character discrete series gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharG.lean#L49-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharG.lean#L49-L83

import Definitions.hex_3c.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_InfCharDSGOf
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Definitions.hex_1e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyCap
import Definitions.hex_96.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopCap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem Formalism.MainNotions.BesselDiscreteSeries.infinitesimal_character_discrete_series_gap : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam →
    Formalism.MainNotions.S.IsDS ε lam σ → ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h → Formalism.MainNotions.GapDS.thrX ε < h →
    ∀ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) σ, ∀ Y : ℂ,
      Formalism.L2.SG.LitS.actU ε σ (Formalism.REAL.qdet (Formalism.L2.SG.LitS.Egl n) (Y + ((n : ℂ) - 1) / 2)) v =
        Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y • v := by sorry
