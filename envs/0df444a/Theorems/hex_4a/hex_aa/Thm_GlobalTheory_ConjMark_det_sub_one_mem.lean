-- Prove2me | Theorems.hex_4a.hex_aa.Thm_GlobalTheory_ConjMark_det_sub_one_mem
-- name    : GlobalTheory.ConjMark.det_sub_one_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:32.906774+00:00
-- url     : https://prove2.me/theorems/4aaa959d-327e-51ef-a8ab-ec87cf337079
-- title:
--   Conj Mark: det sub one mem
-- statement:
--   The Conj Mark construction uses the det sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MarkingConjugateComponentAdelic.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MarkingConjugateComponentAdelic.lean#L52-L68

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_ea.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConj
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_f2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitaryStatement
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletionStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvarianceStatement
import Definitions.hex_27.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompatStatement
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryMatrixOfLatticeIsometry
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
import Definitions.hex_61.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqSmulOfFinrankOne
import Definitions.hex_9f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConjugateComponentAdelic
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.ConjMark
open GlobalTheory.AdLat
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConjMark.det_sub_one_mem {n : ℕ} (I : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≤ 1)
    (cI : Fin n → FractionalIdeal (𝓞 E)⁰ E) (hc : ∀ a, cI a ≠ 0) (k : Matrix (Fin n) (Fin n) (RA F E))
    (h : ∀ i j, (k - 1) i j ∈ hat1 F ((I * (cI i * (cI j)⁻¹) : FractionalIdeal (𝓞 E)⁰ E) : Set E)) :
    k.det - 1 ∈ hat1 F (I : Set E) := by sorry
