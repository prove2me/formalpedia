-- Prove2me | Theorems.hex_65.hex_08.Thm_P2M_GlobalTheory_EtC_CotSheaf_map_res__30ad27b03b48
-- name    : P2M_GlobalTheory_EtC_CotSheaf_map_res__30ad27b03b48
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:52.238253+00:00
-- url     : https://prove2.me/theorems/6508d80f-e8a0-5618-bf27-c59f6d1e24eb
-- title:
--   P2 M Global Theory Et C Cot Sheaf map res  30ad27b03b48: P2 M Global Theory Et C Cot Sheaf map res  30ad27b03b48
-- statement:
--   The P2 M Global Theory Et C Cot Sheaf map res  30ad27b03b48 construction uses the P2 M Global Theory Et C Cot Sheaf map res  30ad27b03b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L35-L37

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
variable {p : ℕ}

theorem P2M_GlobalTheory_EtC_CotSheaf_map_res__30ad27b03b48 {E E' : Spc} (φ : E ⟶ E') {V W : Scheme.{0}} (k : W ⟶ V) (y : Sx E p V) :
    Sx.map φ (y.res k) = (Sx.map φ y).res k := by sorry

alias «GlobalTheory».«EtC».«CotSheaf».«map_res'» := P2M_GlobalTheory_EtC_CotSheaf_map_res__30ad27b03b48
