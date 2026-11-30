-- Prove2me | Theorems.hex_90.hex_cb.Thm_Formalism_L2_SG_Pf_CapCoef_exp_mem_Hm
-- name    : Formalism.L2.SG.Pf.CapCoef.exp_mem_Hm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:18.728725+00:00
-- url     : https://prove2.me/theorems/90cb2920-5d68-53a1-bc38-55499604b5cf
-- title:
--   Cap Coef: exp mem Hm
-- statement:
--   The Cap Coef construction uses the exp mem Hm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L88-L92

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Q : Matrix (Fin n) (Fin n) ℂ}

theorem Formalism.L2.SG.Pf.CapCoef.exp_mem_Hm (hQP : Q * P = 1) (hPQ : P * Q = 1) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε (P * X * Q))
    (t : ℝ) : (NormedSpace.exp ((t : ℂ) • X))ᴴ * (Pᴴ * Jm ε * P) * NormedSpace.exp ((t : ℂ) • X) =
      Pᴴ * Jm ε * P := by sorry
