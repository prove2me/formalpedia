-- Prove2me | Theorems.hex_8e.hex_52.Thm_GlobalTheory_HeckeLocMatrix_mem_iff_ePart
-- name    : GlobalTheory.HeckeLocMatrix.mem_iff_ePart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:25:20.665584+00:00
-- url     : https://prove2.me/theorems/8e522e22-e7ad-5e1a-81f4-7961da4804c8
-- title:
--   Hecke Loc Matrix: mem iff e Part
-- statement:
--   The Hecke Loc Matrix construction uses the mem iff e Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalHeckeMatrixIntermediateLattice.lean#L156-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalHeckeMatrixIntermediateLattice.lean#L156-L187

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct

theorem GlobalTheory.HeckeLocMatrix.mem_iff_ePart (D : D7) (P : Formalism.L2.DIV.Pl D.host.E) (e : AE D) {n : ℕ}
    (Λ M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (he : IsIdemAt e P) (hfg : Λ.FG)
    (hsp : Submodule.span D.host.E (Λ : Set (Fin n → D.host.E)) = ⊤)
    (hPM : P.asIdeal • Λ ≤ M) (hMΛ : M ≤ Λ) (x : Fin n → D.host.E) (hx : x ∈ Λ) :
    x ∈ M ↔ finPart D e • (GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) ∈
      GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) := by sorry
