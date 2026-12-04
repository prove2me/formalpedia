-- Prove2me | Theorems.hex_b9.hex_7a.Thm_GlobalTheory_ThK_Dbl_Hgt_LocInt_of_mul
-- name    : GlobalTheory.ThK.Dbl.Hgt.LocInt.of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:09:15.506946+00:00
-- url     : https://prove2.me/theorems/b97af615-7d40-5004-855d-76219986d978
-- title:
--   Loc Int: of mul
-- statement:
--   The Loc Int construction uses the of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L28-L31

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_d7.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_MemKFinOfFrameIntegral
import Definitions.hex_54.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_40.hex_e0.Thm_GlobalTheory_InertParity_Ev_of_mul
import Theorems.hex_fe.hex_76.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.ThK.Dbl.Hgt.LocInt.of_mul {z : E} {s : 𝓞 F} (hs : s ∉ v.asIdeal) (h : LocInt v (algebraMap F E s * z)) : LocInt v z := by sorry
