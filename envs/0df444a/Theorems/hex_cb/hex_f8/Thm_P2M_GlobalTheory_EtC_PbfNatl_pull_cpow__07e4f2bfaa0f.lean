-- Prove2me | Theorems.hex_cb.hex_f8.Thm_P2M_GlobalTheory_EtC_PbfNatl_pull_cpow__07e4f2bfaa0f
-- name    : P2M_GlobalTheory_EtC_PbfNatl_pull_cpow__07e4f2bfaa0f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:00.460816+00:00
-- url     : https://prove2.me/theorems/cbf84fc9-ed28-58be-97ca-faa42ca2799d
-- title:
--   P2 M Global Theory Et C Pbf Natl pull cpow  07e4f2bfaa0f: P2 M Global Theory Et C Pbf Natl pull cpow  07e4f2bfaa0f
-- statement:
--   The P2 M Global Theory Et C Pbf Natl pull cpow  07e4f2bfaa0f construction uses the P2 M Global Theory Et C Pbf Natl pull cpow  07e4f2bfaa0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackProjBundleFormulaMapOfFactor.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackProjBundleFormulaMapOfFactor.lean#L16-L20

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_07.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProjBundleFormulaMapOfFactor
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PbfNatl

theorem P2M_GlobalTheory_EtC_PbfNatl_pull_cpow__07e4f2bfaa0f (q : ℕ) [NeZero q] (hA : DivisorNaturality) {E E' : Spc} (f : E ⟶ E') (hE' : Inv q E') (x : Ht q E' 2 1) (k : ℕ) :
    pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x : Ht q E 2 1) k := by sorry

alias «GlobalTheory».«EtC».«PbfNatl».«pull_cpow'» := P2M_GlobalTheory_EtC_PbfNatl_pull_cpow__07e4f2bfaa0f
