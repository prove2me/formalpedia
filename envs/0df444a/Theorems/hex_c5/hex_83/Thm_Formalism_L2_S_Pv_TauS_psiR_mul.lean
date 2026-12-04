-- Prove2me | Theorems.hex_c5.hex_83.Thm_Formalism_L2_S_Pv_TauS_psiR_mul
-- name    : Formalism.L2.S.Pv.TauS.psiR_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:47.896417+00:00
-- url     : https://prove2.me/theorems/c583f573-0717-5547-9a43-2843a28b1a15
-- title:
--   Tau S: psi R mul
-- statement:
--   The Tau S construction uses the psi R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L105-L118

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n r : ℕ} (ε : Fin n → Bool) {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ}

theorem Formalism.L2.S.Pv.TauS.psiR_mul (gg : ℕ) (hfe : ∀ a b, hJ ε (f a) (e b) = if a = b then 1 else 0)
    (hfz : ∀ a, hJ ε (f a) z = 0) {g g' : Matrix (Fin n) (Fin n) ℂ} (hg : InS e z g) (hg' : InS e z g') :
    psiR ε gg e f z (g * g') = psiR ε gg e f z g * psiR ε gg e f z g' := by sorry
