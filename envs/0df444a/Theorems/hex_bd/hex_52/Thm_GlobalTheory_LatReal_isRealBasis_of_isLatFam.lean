-- Prove2me | Theorems.hex_bd.hex_52.Thm_GlobalTheory_LatReal_isRealBasis_of_isLatFam
-- name    : GlobalTheory.LatReal.isRealBasis_of_isLatFam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:18:14.659981+00:00
-- url     : https://prove2.me/theorems/bd528a13-3145-5ea8-b071-44d7aa8bf830
-- title:
--   Lat Real: is Real Basis of is Lat Fam
-- statement:
--   The Lat Real construction uses the is Real Basis of is Lat Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeBasisRealBasisOfHolomorphicFamily.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeBasisRealBasisOfHolomorphicFamily.lean#L11-L60

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBasisRealBasisOfHolomorphicFamily
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor.LogCh
set_option autoImplicit false
open Topology
open GlobalTheory GlobalTheory.LatReal

theorem GlobalTheory.LatReal.isRealBasis_of_isLatFam : ∀ (n g r : ℕ) (B : Set (Fin n → ℂ)) (K : (Fin n → ℂ) → Set (Fin g → ℂ))
    (b₀ : Fin n → ℂ) (lam : Fin r → Fin g → ℂ), IsLatFam B K → b₀ ∈ B → Submodule.span ℝ (K b₀) = ⊤ →
    LinearIndependent ℤ lam → (∀ w, w ∈ K b₀ ↔ ∃ k : Fin r → ℤ, w = ∑ j, k j • lam j) →
    LinearIndependent ℝ lam ∧ Submodule.span ℝ (Set.range lam) = ⊤ := by sorry
