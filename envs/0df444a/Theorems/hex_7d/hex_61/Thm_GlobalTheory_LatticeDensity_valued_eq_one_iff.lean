-- Prove2me | Theorems.hex_7d.hex_61.Thm_GlobalTheory_LatticeDensity_valued_eq_one_iff
-- name    : GlobalTheory.LatticeDensity.valued_eq_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:42:10.048035+00:00
-- url     : https://prove2.me/theorems/7d61d74e-41d1-5405-8427-ef031898cf7a
-- title:
--   Lattice Density: valued eq one iff
-- statement:
--   The Lattice Density construction uses the valued eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalDensityOfSelfDualLatticeLemmas.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalDensityOfSelfDualLatticeLemmas.lean#L140-L143

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Definitions.hex_8c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualRealMulRealDualEqOne
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureRealValuedLeExp
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreMassConstOfNormEqOne
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardSumBinaryFormNeZero
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LatticeDensity.valued_eq_one_iff (y : v.adicCompletionIntegers F) :
    Valued.v (y : Fv F v) = 1 ↔ IsLocalRing.residue (v.adicCompletionIntegers F) y ≠ 0 := by sorry
