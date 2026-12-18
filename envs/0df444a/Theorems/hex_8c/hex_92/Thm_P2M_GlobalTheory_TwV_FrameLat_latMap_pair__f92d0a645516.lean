-- Prove2me | Theorems.hex_8c.hex_92.Thm_P2M_GlobalTheory_TwV_FrameLat_latMap_pair__f92d0a645516
-- name    : P2M_GlobalTheory_TwV_FrameLat_latMap_pair__f92d0a645516
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:38:39.569612+00:00
-- url     : https://prove2.me/theorems/8c92bd36-a772-5886-b048-8bcdef06a62a
-- title:
--   P2 M Global Theory Tw V Frame Lat lat Map pair  f92d0a645516: P2 M Global Theory Tw V Frame Lat lat Map pair  f92d0a645516
-- statement:
--   The P2 M Global Theory Tw V Frame Lat lat Map pair  f92d0a645516 construction uses the P2 M Global Theory Tw V Frame Lat lat Map pair  f92d0a645516 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasesCarryWittLattices.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasesCarryWittLattices.lean#L27-L50

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_5a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocBasisMaps
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StdHNatsmulRight
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLocSpOfNatCastSmulMem
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitNatCastOfCoprimeLocal
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLattices
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.FrameLat

theorem P2M_GlobalTheory_TwV_FrameLat_latMap_pair__f92d0a645516 (D : D7) {p : ℕ} (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (ρ : D.host.E →+* K)
    (hu : ∀ s : ℕ, Nat.Coprime s p → IsUnit (s : R)) {N N' : ℕ}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (G : Matrix (Fin N) (Fin N) K) (G' : Matrix (Fin N') (Fin N') K)
    (hG : Formalism.MainNotions.G.colSpan R G = locSp R ρ L) (hG' : Formalism.MainNotions.G.colSpan R G' = locSp R ρ L')
    (B : Matrix (Fin N') (Fin N) D.host.E) (hB : ∃ s : ℕ, Nat.Coprime s p ∧ ∀ x ∈ L, (s : D.host.E) • (B *ᵥ x) ∈ L')
    (hL : Formalism.BasicNotions.IsSDLat D.host.E N L) (hL' : Formalism.BasicNotions.IsSDLat D.host.E N' L') :
    (∀ c, (B.map ρ) *ᵥ (fun x => G x c) ∈ Formalism.MainNotions.G.colSpan R G') ∧
    (∀ c, (B.map (fun y => ρ (D.host.conj y)))ᵀ *ᵥ (fun x => G' x c) ∈ Formalism.MainNotions.G.colSpan R G) := by sorry

alias «GlobalTheory».«TwV».«FrameLat».«latMap_pair'» := P2M_GlobalTheory_TwV_FrameLat_latMap_pair__f92d0a645516
