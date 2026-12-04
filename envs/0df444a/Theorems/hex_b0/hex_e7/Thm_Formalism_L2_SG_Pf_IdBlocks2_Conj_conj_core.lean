-- Prove2me | Theorems.hex_b0.hex_e7.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_conj_core
-- name    : Formalism.L2.SG.Pf.IdBlocks2.Conj.conj_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:47:19.258816+00:00
-- url     : https://prove2.me/theorems/b0e74afc-2bcd-5747-a5b6-09a8f489fc48
-- title:
--   Conj: conj core
-- statement:
--   The Conj construction uses the conj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L64-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L64-L203

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
variable {n r : ℕ} (ε : Fin n → Bool)
variable (gg : ℕ) (E F : Fin r → Fin n → ℂ) (Z Z' : Fin n → ℂ) (g gi : Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.L2.SG.Pf.IdBlocks2.Conj.conj_core (hgi : gi * g = 1) (hgi' : g * gi = 1)
    (hiso : ∀ x y, hJ ε (g *ᵥ x) (g *ᵥ y) = hJ ε x y)
    (hEg : ∀ b : Fin r, g *ᵥ E b - E b ∈ spanLt E b.1) (hEgi : ∀ b : Fin r, gi *ᵥ E b - E b ∈ spanLt E b.1)
    (hZ : g *ᵥ Z' - Z ∈ spanLt E r)
    (hFE : ∀ a b, hJ ε (F a) (E b) = if a = b then 1 else 0)
    (hFZ : ∀ a, hJ ε (F a) Z = 0) (hFZ' : ∀ a, hJ ε (F a) Z' = 0)
    (s : Matrix (Fin n) (Fin n) ℂ) :
    (InS E Z s → InS E Z' (gi * s * g) ∧ psiR ε gg E F Z' (gi * s * g) = psiR ε gg E F Z s) ∧
    (InN ε E Z s → InN ε E Z' (gi * s * g)) := by sorry
