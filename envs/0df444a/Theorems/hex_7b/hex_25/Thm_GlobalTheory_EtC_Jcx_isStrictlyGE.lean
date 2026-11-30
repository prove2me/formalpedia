-- Prove2me | Theorems.hex_7b.hex_25.Thm_GlobalTheory_EtC_Jcx_isStrictlyGE
-- name    : GlobalTheory.EtC.Jcx_isStrictlyGE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:05.304692+00:00
-- url     : https://prove2.me/theorems/7b259bc2-a6a7-5596-b0df-e2fe40b54fca
-- title:
--   Et C: Jcx is Strictly GE
-- statement:
--   The Et C construction uses the Jcx is Strictly GE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleModelCochainComplexIsStrictlyGE.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleModelCochainComplexIsStrictlyGE.lean#L26-L35

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_ee.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleModelCochainComplexIsStrictlyGE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.Jcx_isStrictlyGE (R : Type) [CommRing R] (q N : ℕ) (I : Cx R) (hI : I.IsStrictlyGE 0) :
    (Jcx R q N I).IsStrictlyGE 0 := by sorry
