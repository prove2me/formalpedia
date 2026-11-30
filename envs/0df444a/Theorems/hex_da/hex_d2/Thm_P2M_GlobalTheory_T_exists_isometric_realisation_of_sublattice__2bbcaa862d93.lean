-- Prove2me | Theorems.hex_da.hex_d2.Thm_P2M_GlobalTheory_T_exists_isometric_realisation_of_sublattice__2bbcaa862d93
-- name    : P2M_GlobalTheory_T_exists_isometric_realisation_of_sublattice__2bbcaa862d93
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:35:10.27596+00:00
-- url     : https://prove2.me/theorems/dad21244-c844-4c34-b362-d8e6366ea9cc
-- title:
--   P2 M Global Theory T exists isometric realisation of sublattice  2bbcaa862d93: P2 M Global Theory T exists isometric realisation of sublattice  2bbcaa862d93
-- statement:
--   The P2 M Global Theory T exists isometric realisation of sublattice  2bbcaa862d93 construction uses the P2 M Global Theory T exists isometric realisation of sublattice  2bbcaa862d93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometricRealisationOfSublatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometricRealisationOfSublatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_93.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricRealisationOfSublattice
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_8a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricRealisationOfSublatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_isometric_realisation_of_sublattice__2bbcaa862d93 : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (n : ℕ) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (R : Submodule (𝓞 K) (Fin n → K)), (∀ w, IsUnit (X w).det) → R.FG → ∃ (j : ℕ) (i : Matrix (Fin n) (Fin j) K) (X' : InfinitePlace K → Matrix (Fin j) (Fin j) ℂ) (P : InfinitePlace K → Matrix (Fin n) (Fin j) ℂ) (B : Submodule (𝓞 K) (Fin j → K)), j = rkK R ∧ (∀ w, IsUnit (X' w).det) ∧ (∀ w, (P w)ᴴ * P w = 1) ∧ (∀ w, (X w)⁻¹ * i.map w.embedding = P w * (X' w)⁻¹) ∧ B.FG ∧ Submodule.span K (B : Set (Fin j → K)) = ⊤ ∧ (∀ y ∈ B, i *ᵥ y ∈ R) ∧ (∀ r ∈ R, ∃ y ∈ B, i *ᵥ y = r) ∧ largestSize (Pi.basisFun K (Fin j)) X' B = largestSize (Pi.basisFun K (Fin n)) X R := by sorry

alias «GlobalTheory».«T».«exists_isometric_realisation_of_sublattice'» := P2M_GlobalTheory_T_exists_isometric_realisation_of_sublattice__2bbcaa862d93
