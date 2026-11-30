-- Prove2me | Theorems.hex_b4.hex_61.Thm_Formalism_MainNotions_DIV_quadratic_statement_of_parts
-- name    : Formalism.MainNotions.DIV.quadratic_statement_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:41.628598+00:00
-- url     : https://prove2.me/theorems/b4619257-8459-533d-aefe-7451c0c83f62
-- title:
--   DIV: quadratic statement of parts
-- statement:
--   The DIV construction uses the quadratic statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NoBoundaryComponentOfAbelianAtGenericPoints.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NoBoundaryComponentOfAbelianAtGenericPoints.lean#L16-L24

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}

theorem Formalism.MainNotions.DIV.quadratic_statement_of_parts (large₂ : SizeData₂ D) {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} (X : WeightAlgebra.Prov D B P)
    (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) (Ch Ah Cq Aq C2 A2 CR Bx CT A : ℝ)
    (hb : WeightFamilies.Stmt large₂ B K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq)
    (h8 : WeightAlgebra.Stmt large₂ X K H Ch Ah Cq Aq C2 A2 CR Bx CT A)
    (a1 : WeightAlgebra.adm1 B) (a2 : WeightAlgebra.adm2 large₂ X H.CA H.C1 H.A1 K.CG K.AG) (a3 : WeightAlgebra.adm3 large₂ X H.CA K.Cf K.Af)
    (a4 : WeightAlgebra.ArchimedeanSignatureMatching large₂ X H.CA H.C1 H.A1 K.CW K.AW) (b3 : WeightFamilies.adm3 B) (bB : WeightFamilies.TransferenceTheoremCond) (bC : WeightFamilies.ChowlaSelbergPeriod large₂) :
    WeightAlgebra.Conclusion1 large₂ X H C2 A2 CR CT ∧ WeightAlgebra.Conclusion2 large₂ X H C2 A2 CR Bx CT A := by sorry
