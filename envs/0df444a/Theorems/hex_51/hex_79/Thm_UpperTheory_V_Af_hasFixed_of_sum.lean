-- Prove2me | Theorems.hex_51.hex_79.Thm_UpperTheory_V_Af_hasFixed_of_sum
-- name    : UpperTheory.V.Af.hasFixed_of_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:15:33.832803+00:00
-- url     : https://prove2.me/theorems/5179b90d-c630-507e-847b-03d7848ea5f3
-- title:
--   Af: has Fixed of sum
-- statement:
--   The Af construction uses the has Fixed of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SatOfFixed.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SatOfFixed.lean#L12-L48

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SatOfFixed
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Af.hasFixed_of_sum {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G V) (hσ : GlobalTheory.PRep.IsSmooth σ) (ρ : Representation ℂ G W)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (h : ⨆ f : {f : V →ₗ[ℂ] W // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1 = ⊤) (hf : HasFixed ρ K) :
    HasFixed σ K := by sorry
