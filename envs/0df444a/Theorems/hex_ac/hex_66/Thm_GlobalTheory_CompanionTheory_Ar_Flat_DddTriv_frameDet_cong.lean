-- Prove2me | Theorems.hex_ac.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_frameDet_cong
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.frameDet_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:19.771035+00:00
-- url     : https://prove2.me/theorems/ac669443-4031-4b23-b003-33b06772a766
-- title:
--   Ddd Triv: frame Det cong
-- statement:
--   The Ddd Triv construction uses the frame Det cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L130-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L130-L199

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
variable {p q : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.frameDet_cong {R : Subring Ω} {ϖ : Ω} (hϖ : ϖ ∈ R)
    {J J₂ : Matrix (Fin (p + q)) (Fin p) Ω} {S S₂ : Matrix (Fin q) (Fin (p + q)) Ω}
    {T T₂ : Matrix (Fin (p + q)) (Fin q) Ω} {M : Matrix (Fin p) (Fin p) Ω} {B : Matrix (Fin q) (Fin q) Ω}
    (hJ : IntM R J) (hS : IntM R S) (hT : IntM R T) (hJ₂ : IntM R J₂) (hS₂ : IntM R S₂) (hT₂ : IntM R T₂)
    (hM : IntM R M) (hB : IntM R B)
    (h0 : CongM R ϖ (S * J) 0) (h2 : CongM R ϖ (S * T) 1) (hu : UnitIn R (frameDet J T))
    (h2' : CongM R ϖ (S₂ * T₂) 1) (hJM : CongM R ϖ J₂ (J * M)) (hSB : CongM R ϖ S (B * S₂)) :
    ∃ c ∈ R, frameDet J₂ T₂ - frameDet J T * M.det * B.det = ϖ * c := by sorry
