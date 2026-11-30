-- Prove2me | Theorems.hex_91.hex_17.Thm_GlobalTheory_UTrans_StrongApprox_glue
-- name    : GlobalTheory.UTrans.StrongApprox.glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:29.149168+00:00
-- url     : https://prove2.me/theorems/9117cb00-d85b-57af-a56c-549e502eaf20
-- title:
--   Strong Approx: glue
-- statement:
--   The Strong Approx construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StrongApproximation.lean#L120-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StrongApproximation.lean#L120-L152

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.UTrans.StrongApprox.glue {H : AddSubgroup (Fin n → R)} {M d t k e : ℕ} (hM : IsUnit (M : R))
    (ht : t.Coprime (M * d)) (hk : k.Coprime (M * d)) {g m m' C W : Matrix (Fin n) (Fin n) R}
    (hg : (d : R) • g ∈ stab H) (hC : C ∈ stab H) (hW : W ∈ stab H)
    (hm' : (((M * d) ^ e : ℕ) : R) • m' ∈ stab H)
    (h1 : (t : R) • (m * g - 1) = (M : R) • C) (h2 : (k : R) • (m' - m) = ((M * d : ℕ) : R) • W) :
    ∃ Y ∈ stab H, m' * g = 1 + (M : R) • Y := by sorry
