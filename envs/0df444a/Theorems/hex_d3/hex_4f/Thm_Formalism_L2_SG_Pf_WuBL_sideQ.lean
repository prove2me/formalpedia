-- Prove2me | Theorems.hex_d3.hex_4f.Thm_Formalism_L2_SG_Pf_WuBL_sideQ
-- name    : Formalism.L2.SG.Pf.WuBL.sideQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:03:03.143983+00:00
-- url     : https://prove2.me/theorems/d34f9e30-74f6-5866-a248-e2f058f5070e
-- title:
--   Wu BL: side Q
-- statement:
--   The Wu BL construction uses the side Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L201-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L201-L261

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuBL
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.Pf.WuBL.sideQ (hRT : ReproTr) (hL2 : L2RightTranslation) (hGp : GapOfHyp) {C : Choice X θ} (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (hLF : LocFactor C) (hCols : ∀ u τ, ColsTypeTr C u τ) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    ∃ h : ℝ, Formalism.QuantumDeterminants.IsHCParam (lamD D τ) ∧
      IsDSHpk D.R.k D.R.rS (epsSH D.R) (lamD D τ) (sigB X (C.Q τ) (C.Qi τ) τ) ∧
      Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamD D τ) h ∧ Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h ∧
      Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (zB X (C.Qi τ) u τ) ∧ 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) ∧
      cS D ≠ 0 ∧
      IsHCTypeW D.R.k D.R.rS (zB X (C.Qi τ) u τ) (fun i => ((D.hcW u τ).u i : ℝ)) (piB X (C.Q τ) (C.Qi τ) u τ) ∧
      IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamD D τ) (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ) ∧
      Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)) (muGB X (C.Q τ) (C.Qi τ) τ) ∧
      Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UWset D.R.k D.R.rS (zB X (C.Qi τ) u τ)) (C.muW u τ) ∧
      Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) (muNB D θ) ∧
      Formalism.MainNotions.S.IsQuotMeas (muGB X (C.Q τ) (C.Qi τ) τ) (muS (C.muW u τ) (muNB D θ)) (C.nuS u τ) ∧
      ContinuousOn (fun x => wT C u τ (x * C.y τ)) (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)) ∧
      IsSPsiEquiv (zB X (C.Qi τ) u τ) (Formalism.QuantumDeterminants.psi D.R.k D.R.rS (zB X (C.Qi τ) u τ) (cS D))
        (piB X (C.Q τ) (C.Qi τ) u τ) (fun x => wT C u τ (x * C.y τ)) ∧
      (∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS),
        Integrable (fun g : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS =>
          eFun (muGB X (C.Q τ) (C.Qi τ) τ) (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ) (Matrix.of g) •
            (fun x => wT C u τ (x * C.y τ)) (x * Matrix.of g)) (muGB X (C.Q τ) (C.Qi τ) τ) ∧
        rconv (muGB X (C.Q τ) (C.Qi τ) τ) (eFun (muGB X (C.Q τ) (C.Qi τ) τ) (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ))
          (fun x => wT C u τ (x * C.y τ)) x = wT C u τ (x * C.y τ)) ∧
      l2SG (C.nuS u τ) (fun x => wT C u τ (x * C.y τ)) ≠ 0 ∧ l2SG (C.nuS u τ) (fun x => wT C u τ (x * C.y τ)) < ⊤ := by sorry
