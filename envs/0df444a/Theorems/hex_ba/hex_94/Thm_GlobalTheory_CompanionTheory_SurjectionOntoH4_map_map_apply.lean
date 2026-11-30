-- Prove2me | Theorems.hex_ba.hex_94.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_map_map_apply
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.map_map_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:21.497688+00:00
-- url     : https://prove2.me/theorems/ba947626-9a55-5c1c-98bc-35135cd03699
-- title:
--   Surjection Onto H4: map map apply
-- statement:
--   The Surjection Onto H4 construction uses the map map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L62-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L62-L90

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [CommRing K] {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.map_map_apply (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) (v : Ω[A⁄K]) :
    letI : Algebra A B := φ.toRingHom.toAlgebra
    letI : Algebra B C := χ.toRingHom.toAlgebra
    letI : Algebra A C := (χ.comp φ).toRingHom.toAlgebra
    haveI : IsScalarTower K A B := IsScalarTower.of_algHom φ
    haveI : IsScalarTower K B C := IsScalarTower.of_algHom χ
    haveI : IsScalarTower K A C := IsScalarTower.of_algHom (χ.comp φ)
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B v) = KaehlerDifferential.map K K A C v := by sorry
