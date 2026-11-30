-- Prove2me | Theorems.hex_be.hex_97.Thm_GlobalTheory_AutFunCompare_infTens_ext
-- name    : GlobalTheory.AutFunCompare.infTens_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:24:42.375619+00:00
-- url     : https://prove2.me/theorems/be974018-e93d-5870-9354-36993fc05821
-- title:
--   Aut Fun Compare: inf Tens ext
-- statement:
--   The Aut Fun Compare construction uses the inf Tens ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqOrConjOfPlaceOf.lean#L209-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqOrConjOfPlaceOf.lean#L209-L226

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
omit [NumberField E] [StarRing E]

theorem GlobalTheory.AutFunCompare.infTens_ext {z z' : Ainf F ⊗[F] E} (h : ∀ w : InfinitePlace F,
    Algebra.TensorProduct.map (evW w) (AlgHom.id F E) z =
    Algebra.TensorProduct.map (evW w) (AlgHom.id F E) z') : z = z' := by sorry
