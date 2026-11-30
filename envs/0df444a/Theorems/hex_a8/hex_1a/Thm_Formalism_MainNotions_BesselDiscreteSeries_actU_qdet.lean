-- Prove2me | Theorems.hex_a8.hex_1a.Thm_Formalism_MainNotions_BesselDiscreteSeries_actU_qdet
-- name    : Formalism.MainNotions.BesselDiscreteSeries.actU_qdet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:50.901236+00:00
-- url     : https://prove2.me/theorems/a81ac567-7ca6-5e0a-8f0a-eee1c02edd3a
-- title:
--   Bessel Discrete Series: act U qdet
-- statement:
--   The Bessel Discrete Series construction uses the act U qdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L71-L75

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem Formalism.MainNotions.BesselDiscreteSeries.actU_qdet (hσ : IsURepOn (UJset ε) σ) (u : ℂ) (v : H) (hv : v ∈ smD ε σ) :
    Formalism.L2.SG.LitS.actU ε σ (Formalism.REAL.qdet (Formalism.L2.SG.LitS.Egl n) u) v =
      ((Formalism.REAL.qdet (smE ε σ) u ⟨v, hv⟩ : smD ε σ) : H) := by sorry
