-- Prove2me | Theorems.hex_82.hex_71.Thm_GlobalTheory_ThK_PlaneCo_VacSB_base_span
-- name    : GlobalTheory.ThK.PlaneCo.VacSB.base_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:33.98882+00:00
-- url     : https://prove2.me/theorems/8271cb80-8330-524b-9ffd-8cb6f682344f
-- title:
--   Vac SB: base span
-- statement:
--   The Vac SB construction uses the base span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceRingOverPrime.lean#L234-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceRingOverPrime.lean#L234-L254

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRingOverPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.VacSB

theorem GlobalTheory.ThK.PlaneCo.VacSB.base_span {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {K : Type} [Fintype K]
    (T : Set (K → F)) (hT : Submodule.span F T = ⊤) (S : Set (K → Fv F v))
    (hTS : ∀ t ∈ T, (fun k => algebraMap F (Fv F v) (t k)) ∈ S) : Submodule.span (Fv F v) S = ⊤ := by sorry
