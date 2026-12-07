-- Prove2me | Theorems.hex_be.hex_3c.Thm_GlobalTheory_SphLineLoc_compFin_liftV_smul
-- name    : GlobalTheory.SphLineLoc.compFin_liftV_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:34.876469+00:00
-- url     : https://prove2.me/theorems/be3cea39-c197-5aa5-af0a-f856614766fb
-- title:
--   Sph Line Loc: comp Fin lift V smul
-- statement:
--   The Sph Line Loc construction uses the comp Fin lift V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryIsoStabilizer.lean#L213-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryIsoStabilizer.lean#L213-L215

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.KBridge
variable {n : ℕ}

theorem GlobalTheory.SphLineLoc.compFin_liftV_smul {v u : Pl F} (h : u ≠ v) (x : AE F E) :
    compFin F E u (GlobalTheory.LatVac.liftV v 1 • x) = 0 := by sorry
