-- Prove2me | Theorems.hex_d0.hex_7d.Thm_GlobalTheory_FibreAtTauEmb_mem_NW_iff
-- name    : GlobalTheory.FibreAtTauEmb.mem_NW_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:30.164898+00:00
-- url     : https://prove2.me/theorems/d07d2ae4-228f-55b9-8c64-b1811edab9e2
-- title:
--   Fibre At Tau Emb: mem NW iff
-- statement:
--   The Fibre At Tau Emb construction uses the mem NW iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedEmbeddingRealComponentUnipotentRadical.lean#L61-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedEmbeddingRealComponentUnipotentRadical.lean#L61-L108

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingRealComponentUnipotentRadical
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FibreAtTauEmb
variable {n r : ℕ} {ε : Fin n → Bool} {G P : Matrix (Fin n) (Fin n) ℂ} {K : Matrix (Fin n) (Fin r) ℂ}

theorem GlobalTheory.FibreAtTauEmb.mem_NW_iff (hP : IsUnit P) (hPG : Pᴴ * Formalism.REAL.Jm ε * P = G) (hG : Gᴴ = G) (u : Formalism.REAL.UJ ε)
    (m : Matrix (Fin n) (Fin n) ℂ) (hu : Formalism.MainNotions.S.umat u = P * m * P⁻¹) :
    u ∈ GlobalTheory.Dec.NW ε (LinearMap.range (P * K).mulVecLin) ↔
      ((m - 1) * K = 0 ∧ (Kᴴ * G) * (m - 1) = 0 ∧ ∀ y, (Kᴴ * G) *ᵥ y = 0 → ∃ a, (m - 1) *ᵥ y = K *ᵥ a) := by sorry
