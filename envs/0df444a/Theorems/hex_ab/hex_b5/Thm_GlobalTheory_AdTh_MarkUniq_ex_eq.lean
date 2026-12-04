-- Prove2me | Theorems.hex_ab.hex_b5.Thm_GlobalTheory_AdTh_MarkUniq_ex_eq
-- name    : GlobalTheory.AdTh.MarkUniq.ex_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:51:47.877847+00:00
-- url     : https://prove2.me/theorems/abb515f3-f5da-57c1-bd15-f0c10b377917
-- title:
--   Mark Uniq: ex eq
-- statement:
--   The Mark Uniq construction uses the ex eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryComponentFrameMarkingUniformisation.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryComponentFrameMarkingUniformisation.lean#L40-L63

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueLinearLiftUniformisedFibres
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_bd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicativeStatement
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_26.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryComponentFrameMarkingUniformisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MarkUniq
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {s : KA l →+* ℂ} {g g' : ℕ} {ty : Fin g → (E →+* ℂ)} {ty' : Fin g' → (E →+* ℂ)}

theorem GlobalTheory.AdTh.MarkUniq.ex_eq (F : FamilyUnif Xo s ty') (i : Fin F.n) (P : (F.Di i).La →+ (Fin g' → ℂ)) (hP : IsPeriod (F.Di i) ty' P)
    (ex : (Fin g → ℂ) → (Over.mk (F.u i P) ⟶ Xo.univ.t.G)) (hadd : ∀ z w, ex (z + w) = ex z * ex w)
    (hol : IsHolTo Set.univ (fun z => (ex z).left)) (R : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ))
    (v : ∀ j : Fin g, epsPt (F.u i P) ⟶ Xo.univ.t.G)
    (h1 : ∀ j, IsDerivAt0 (fun z => (ex z).left) (Pi.single j 1) (v j).left)
    (h2 : ∀ j, IsDerivAt0 (fun z => (F.ex i P z).left) (R (Pi.single j 1)) (v j).left) (z : Fin g → ℂ) :
    F.ex i P (R z) = ex z := by sorry
