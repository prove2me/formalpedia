-- Prove2me | Theorems.hex_58.hex_0f.Thm_PositivityTheory_KB_PsiBlockMatrix_psi_eq
-- name    : PositivityTheory.KB.PsiBlockMatrix.psi_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:11:40.030242+00:00
-- url     : https://prove2.me/theorems/580ffa7e-585d-5bcd-ad72-2eccbe2f8a7e
-- title:
--   Psi Block Matrix: psi eq
-- statement:
--   The Psi Block Matrix construction uses the psi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L13-L17

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PsiBlockMatrix

theorem PositivityTheory.KB.PsiBlockMatrix.psi_eq (R : Type) [CommRing R] (q n : ℕ) :
    psi R q n = (blk R q n).comp (MonoidHom.pi fun _ : Fin q => MonoidHom.id (GL (Fin n) R)) := by sorry
