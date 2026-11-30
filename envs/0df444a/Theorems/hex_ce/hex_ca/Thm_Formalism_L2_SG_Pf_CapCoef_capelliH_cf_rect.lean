-- Prove2me | Theorems.hex_ce.hex_ca.Thm_Formalism_L2_SG_Pf_CapCoef_capelliH_cf_rect
-- name    : Formalism.L2.SG.Pf.CapCoef.capelliH_cf_rect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:48:04.932321+00:00
-- url     : https://prove2.me/theorems/ceca9a38-a732-5e3f-8cd9-f9cc521306a9
-- title:
--   Cap Coef: capelli H cf rect
-- statement:
--   The Cap Coef construction uses the capelli H cf rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L247-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L247-L264

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.L2.SG.Pf.CapCoef.capelliH_cf_rect {N m : ℕ} {ε : Fin N → Bool} {σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)}
    (hσ : IsURepOn (UJset ε) σ) {P : Matrix (Fin N) (Fin m) ℂ} {Q : Matrix (Fin m) (Fin N) ℂ} (hQP : Q * P = 1)
    (hPQ : P * Q = 1) (a : H) (T : E) (x : smD ε σ) (f : Matrix (Fin m) (Fin m) ℂ → E)
    (hf : ∀ h, hᴴ * (Pᴴ * Jm ε * P) * h = Pᴴ * Jm ε * P → f h = (inner ℂ a (σ (P * h * Q) x)) • T)
    (u : ℂ) {g : Matrix (Fin m) (Fin m) ℂ} (hg : gᴴ * (Pᴴ * Jm ε * P) * g = Pᴴ * Jm ε * P) :
    Formalism.QuantumDeterminants.capelliH (Pᴴ * Jm ε * P) u f g =
      (inner ℂ a (σ (P * g * Q) ((Formalism.REAL.qdet (smE ε σ) u x : smD ε σ) : H))) • T := by sorry
