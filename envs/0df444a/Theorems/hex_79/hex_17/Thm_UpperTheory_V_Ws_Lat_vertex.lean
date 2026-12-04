-- Prove2me | Theorems.hex_79.hex_17.Thm_UpperTheory_V_Ws_Lat_vertex
-- name    : UpperTheory.V.Ws.Lat.vertex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:22:39.192083+00:00
-- url     : https://prove2.me/theorems/79173724-9525-5a6a-9e66-ef8f8279fc27
-- title:
--   Lat: vertex
-- statement:
--   The Lat construction uses the vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicLattices/Vertex.lean#L45-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicLattices/Vertex.lean#L45-L111

import Definitions.hex_ce.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_CompanionTheory
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_7a.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RootSystemLinearProgramCases
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_LowerSymplecticEntriesEq
import Definitions.hex_96.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_Vertex
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Lat

theorem UpperTheory.V.Ws.Lat.vertex :
    ∀ {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {Γ : Type} [Group Γ] [TopologicalSpace Γ] (P : PD Unit Γ 𝔞.V), 𝔞.Small P → IsLow (P.n ()) →
      (∀ g i j, i ≠ j → P.r g i j ∈ maximalIdeal 𝔞.V) → (∀ i j, i ≠ j → wt i j ≠ -wPs → P.n () i j ∈ maximalIdeal 𝔞.V) → StarE P.r →
      ∃ (t : 𝔞.Kˣ × 𝔞.Kˣ) (P' : PD Unit Γ 𝔞.V), TConj 𝔞.toK t P P' ∧ CompanionTheory (Tight (P'.map (residue 𝔞.V))) := by sorry
