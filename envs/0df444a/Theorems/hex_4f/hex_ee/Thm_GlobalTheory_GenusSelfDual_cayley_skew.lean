-- Prove2me | Theorems.hex_4f.hex_ee.Thm_GlobalTheory_GenusSelfDual_cayley_skew
-- name    : GlobalTheory.GenusSelfDual.cayley_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:51.239699+00:00
-- url     : https://prove2.me/theorems/4fee135a-4034-5aab-af3d-f984cf4e7099
-- title:
--   Genus Self Dual: cayley skew
-- statement:
--   The Genus Self Dual construction uses the cayley skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L20-L38

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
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
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
variable {M : Type*} [Ring M] [StarRing M]

theorem GlobalTheory.GenusSelfDual.cayley_skew {u w : M} (hu : star u * u = 1) (hw : (1 + u) * w = 1) (hw' : w * (1 + u) = 1) :
    star ((1 - u) * w) = -((1 - u) * w) ∧ (1 + (1 - u) * w) * (1 + u) = 2 := by sorry
