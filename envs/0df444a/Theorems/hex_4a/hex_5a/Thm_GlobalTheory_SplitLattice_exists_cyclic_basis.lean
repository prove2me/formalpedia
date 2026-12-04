-- Prove2me | Theorems.hex_4a.hex_5a.Thm_GlobalTheory_SplitLattice_exists_cyclic_basis
-- name    : GlobalTheory.SplitLattice.exists_cyclic_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:02:20.729238+00:00
-- url     : https://prove2.me/theorems/4a5a4cbf-ad24-53d7-a475-53dbca4ce702
-- title:
--   Split Lattice: exists cyclic basis
-- statement:
--   The Split Lattice construction uses the exists cyclic basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEqOneOfIsUnit.lean#L56-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEqOneOfIsUnit.lean#L56-L85

import Mathlib
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorOfSeparableCharpolyField
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorSemilocalOfCyclicVectorField
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_3a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqOneOfIsUnit
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Tw Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitLattice
variable {E : Type} [NormedField E] [IsUltrametricDist E]

theorem GlobalTheory.SplitLattice.exists_cyclic_basis {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hs : ∃ u v : Polynomial E, (∀ i, ‖u.coeff i‖ ≤ 1) ∧ (∀ i, ‖v.coeff i‖ ≤ 1) ∧
      u * M.charpoly + v * Polynomial.derivative M.charpoly = 1) :
    ∃ K : Matrix (Fin n) (Fin n) (ball : ValuationSubring E), IsUnit K.det ∧
      M * K.map ι = K.map ι * GlobalTheory.Orb.companionMat n M.charpoly := by sorry
