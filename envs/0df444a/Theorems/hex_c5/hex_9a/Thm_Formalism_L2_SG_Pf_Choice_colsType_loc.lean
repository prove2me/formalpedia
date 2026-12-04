-- Prove2me | Theorems.hex_c5.hex_9a.Thm_Formalism_L2_SG_Pf_Choice_colsType_loc
-- name    : Formalism.L2.SG.Pf.Choice.colsType_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:06:09.824528+00:00
-- url     : https://prove2.me/theorems/c59ab094-fa0e-5fad-995a-bd2fd43d73e3
-- title:
--   Choice: cols Type loc
-- statement:
--   The Choice construction uses the cols Type loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L829-L844
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L829-L844

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.Choice.colsType_loc {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r) (lam : ℂ) (hlam : lam ≠ 0)
    (e f : Fin r → Fin n → ℂ) (wf : Fin k → Fin n → ℂ) (z : Fin n → ℂ) {T : ℝ} (hT : 0 < T)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0) (hez : ∀ a, hJ ε (e a) (z0v T z) = 0)
    (hfz : ∀ a, hJ ε (f a) (z0v T z) = 0) (hzz : hJ ε (z0v T z) (z0v T z) = -1)
    (hww : ∀ a b, hJ ε (wf a) (wf b) = if a = b then 1 else 0) (hew : ∀ c a, hJ ε (e c) (wf a) = 0)
    (hfw : ∀ c a, hJ ε (f c) (wf a) = 0) (hzw : ∀ a, hJ ε (z0v T z) (wf a) = 0)
    (hcolE : ∀ a : Fin r, Q *ᵥ Pi.single (eI k r a) 1 = lam ^ (r - (a : ℕ)) • e a)
    (hcolF : ∀ a : Fin r, Q *ᵥ Pi.single (esI k r a) 1 = (star (lam ^ (r - (a : ℕ))))⁻¹ • f a)
    (hTz : Tz k r (Qi *ᵥ z) = T) {u : Fin k → ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {πl : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)} (hπ : Formalism.MainNotions.S.IsHCTypeU k u πl) :
    Formalism.MainNotions.S.IsHCTypeW k r (Qi *ᵥ z) u (fun m => πl (Formalism.L2.SG.RealObj.matQ ε wf (Q * m * Qi))) := by sorry
