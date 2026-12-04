-- Prove2me | Theorems.hex_85.hex_aa.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hcType_inequiv
-- name    : Formalism.L2.SG.Pf.IdBlocks2.HW.hcType_inequiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:59:07.852913+00:00
-- url     : https://prove2.me/theorems/85aa9590-cb65-59a3-a81b-ccbe6e945432
-- title:
--   HW: hc Type inequiv
-- statement:
--   The HW construction uses the hc Type inequiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L470-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L470-L494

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

theorem Formalism.L2.SG.Pf.IdBlocks2.HW.hcType_inequiv {u u' : Fin k → ℝ} {σ : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)}
    {σ' : Matrix (Fin k) (Fin k) ℂ → (V' →L[ℂ] V')} (hσ : IsHCTypeU k u σ) (hσ' : IsHCTypeU k u' σ')
    (huu : u ≠ u') (N : V' →ₗ[ℂ] V) (hN : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∀ x, N (σ' g x) = σ g (N x)) :
    N = 0 := by sorry
