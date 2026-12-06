-- Prove2me | Theorems.hex_ce.hex_9d.Thm_GlobalTheory_IdemAdj_idem_adj
-- name    : GlobalTheory.IdemAdj.idem_adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:15:06.142385+00:00
-- url     : https://prove2.me/theorems/ce9d5d4b-5496-5fee-a0e6-fed43a4626f9
-- title:
--   Idem Adj: idem adj
-- statement:
--   The Idem Adj construction uses the idem adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdempotentFiniteRankAdjointCuspidal.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdempotentFiniteRankAdjointCuspidal.lean#L67-L93

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfiniteStatement
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSemisimpleOfLocallyFiniteCompactGroupStatement
import Definitions.hex_90.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplementWithoutCommonIrreducibleTypesStatement
import Definitions.hex_87.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOrthogonalOfNoCommonIrreducibleTypesStatement
import Definitions.hex_6a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTypeClosurePreservedByArchCompactIntertwStatement
import Definitions.hex_3a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidal
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.IdemAdj.idem_adj {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) (σ : G →* G) {H : Subgroup G} (hH : IsCompact (H : Set G))
    (hH' : IsCompact ((H.map σ : Subgroup G) : Set G)) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ k φ ψ, B (ρ k φ) (ρ (σ k) ψ) = B φ ψ) (φ ψ : V) :
    B (LocGL.idem hρ hH φ) ψ = B φ (LocGL.idem hρ hH' ψ) := by sorry
