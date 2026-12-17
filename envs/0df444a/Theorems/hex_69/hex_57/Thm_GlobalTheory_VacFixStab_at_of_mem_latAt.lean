-- Prove2me | Theorems.hex_69.hex_57.Thm_GlobalTheory_VacFixStab_at_of_mem_latAt
-- name    : GlobalTheory.VacFixStab.at_of_mem_latAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:38:36.70637+00:00
-- url     : https://prove2.me/theorems/695789df-1ccd-5803-a760-4f4faa21781a
-- title:
--   Vac Fix Stab: at of mem lat At
-- statement:
--   The Vac Fix Stab construction uses the at of mem lat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedVacuumFixedByStabilizer.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedVacuumFixedByStabilizer.lean#L54-L63

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBothStabilisersFixVacuumStatement
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerFixesVacuumLeftStatement
import Definitions.hex_43.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalVacuumFixedStatement
import Definitions.hex_a5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalVacuumFixedDualStatement
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.VacFixStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.VacFixStab.at_of_mem_latAt {n : ℕ} (X : Spc F E n) (v : Pl F) {z : Fin n → AE F E} (hz : z ∈ GlobalTheory.InertSph.latAt X v) :
    At (evFin F v) z := by sorry
