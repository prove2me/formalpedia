-- Prove2me | Theorems.hex_9c.hex_7b.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hc_mul
-- name    : Formalism.L2.SG.Pf.IdBlocks2.HW.hc_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:59:16.429349+00:00
-- url     : https://prove2.me/theorems/9c7b8fc5-8821-5d6e-bc41-1d4663fa4149
-- title:
--   HW: hc mul
-- statement:
--   The HW construction uses the hc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L440-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L440-L444

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
variable {k : ℕ} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']

theorem Formalism.L2.SG.Pf.IdBlocks2.HW.hc_mul {u : Fin k → ℝ} {σ : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)} (hσ : IsHCTypeU k u σ)
    {g h : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos k)) (hh : h ∈ Formalism.REAL.Kset (allPos k))
    (p : V) : σ (g * h) p = σ g (σ h p) := by sorry
