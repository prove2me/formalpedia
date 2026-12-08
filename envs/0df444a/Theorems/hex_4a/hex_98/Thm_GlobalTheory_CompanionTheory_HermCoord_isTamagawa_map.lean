-- Prove2me | Theorems.hex_4a.hex_98.Thm_GlobalTheory_CompanionTheory_HermCoord_isTamagawa_map
-- name    : GlobalTheory.CompanionTheory.HermCoord.isTamagawa_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:25:07.723711+00:00
-- url     : https://prove2.me/theorems/4a98ca8d-f40f-545e-b2ae-37340ac0b82e
-- title:
--   Herm Coord: is Tamagawa map
-- statement:
--   The Herm Coord construction uses the is Tamagawa map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesTracePairing.lean#L357-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesTracePairing.lean#L357-L401

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_33.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesTracePairing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermCoord
variable {D : D7} {r : ℕ}

theorem GlobalTheory.CompanionTheory.HermCoord.isTamagawa_map {lam : Measure (hermA D r)} {𝓖 : Set (hermA D r)} (h : IsCovolOneH lam 𝓖) {n : ℕ}
    (c : (Fin n → AF D.host.F) ≃ₜ+ hermA D r)
    (h1 : ∀ w : Fin n → D.host.F, (c fun i => algebraMap D.host.F (AF D.host.F) (w i)).1 ∈ ratMx D r r)
    (h2 : ∀ b : hermA D r, b.1 ∈ ratMx D r r →
      ∃ w : Fin n → D.host.F, c.symm b = fun i => algebraMap D.host.F (AF D.host.F) (w i)) :
    GlobalTheory.SWLit.IsTamagawa D.host.F (Fin n) (lam.map c.symm) := by sorry
