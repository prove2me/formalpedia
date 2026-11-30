-- Prove2me | Theorems.hex_94.hex_e7.Thm_GlobalTheory_AnPer_Charts_ptHom_eq_comp
-- name    : GlobalTheory.AnPer.Charts.ptHom_eq_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:57:42.26002+00:00
-- url     : https://prove2.me/theorems/94e75a64-6356-592a-923f-778dec12ca8a
-- title:
--   Charts: pt Hom eq comp
-- statement:
--   The Charts construction uses the pt Hom eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantCochainOneConstOnDegree.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantCochainOneConstOnDegree.lean#L29-L31

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterFunctionOfFibreDerivZero
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslationStatement
import Definitions.hex_a0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphismStatement
import Definitions.hex_e5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantCochainOneConstOnDegree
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
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}

theorem GlobalTheory.AnPer.Charts.ptHom_eq_comp (K : Charts F) {m : Λ} {k : K.K} (T : K.Obj) (e : K.le m T.k k) :
    ptHom T e = ptHom (K.triv T.k) e ≫ ptHom T (K.le_refl T.k) := by sorry
