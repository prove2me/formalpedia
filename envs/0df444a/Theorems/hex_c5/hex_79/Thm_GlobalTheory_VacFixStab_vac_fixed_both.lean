-- Prove2me | Theorems.hex_c5.hex_79.Thm_GlobalTheory_VacFixStab_vac_fixed_both
-- name    : GlobalTheory.VacFixStab.vac_fixed_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:41:15.941355+00:00
-- url     : https://prove2.me/theorems/c5791dc0-81f0-5dfa-a6f5-6bee55d70291
-- title:
--   Vac Fix Stab: vac fixed both
-- statement:
--   The Vac Fix Stab construction uses the vac fixed both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedVacuumFixedByStabilizer.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedVacuumFixedByStabilizer.lean#L82-L95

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
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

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

theorem GlobalTheory.VacFixStab.vac_fixed_both : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ v : Pl F, v ∉ X.T →
    (∀ K : Subgroup (UA σ G.V.J), IsStab B K → ∀ k ∈ KAt K (evFin F v),
      Acts (evFin F v) (om (k, 1)) (G.M.vac v) (G.M.vac v)) ∧
    (∀ K : Subgroup (UA σ G.V'.J), IsStab B K → ∀ k ∈ KAt K (evFin F v),
      Acts (evFin F v) (om' (k, 1)) (G.M'.vac v) (G.M'.vac v)) := by sorry
