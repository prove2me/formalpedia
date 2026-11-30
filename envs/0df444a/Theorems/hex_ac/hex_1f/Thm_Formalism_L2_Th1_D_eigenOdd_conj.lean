-- Prove2me | Theorems.hex_ac.hex_1f.Thm_Formalism_L2_Th1_D_eigenOdd_conj
-- name    : Formalism.L2.Th1.D.eigenOdd_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:57.072749+00:00
-- url     : https://prove2.me/theorems/ac1fdaf1-79d8-5513-b957-ab6ac9b8ba6a
-- title:
--   D: eigen Odd conj
-- statement:
--   The D construction uses the eigen Odd conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L72-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L72-L86

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)

theorem Formalism.L2.Th1.D.eigenOdd_conj (K : Type) [Field K] (l d : ℕ) [NeZero d] (σ : K →+* K) (hl : 2 ≤ l)
    (ι : Type) [Fintype ι] (om oms : ι → K) (b : K) (c : ι → ι → K)
    (hc : ∀ r r', σ (σ (c r' r)) = c r' r)
    (hact : ∀ r, b * oms r = ∑ r', c r' r * oms r') (s : ZMod d) (hs : s.val % 2 = 1) :
    MvPowerSeries.subst (fun x : Bool × ι => if x.1 = true then
        PowerSeries.subst (∑ r, MvPowerSeries.C (σ (c x.2 r)) * at1 (true, r) (lgF K l)) (expF K l)
        else (MvPowerSeries.X x : MvPowerSeries (Bool × ι) K)) (zXY l σ om oms s) =
      MvPowerSeries.C (σ^[s.val] b) * zXY l σ om oms s := by sorry
