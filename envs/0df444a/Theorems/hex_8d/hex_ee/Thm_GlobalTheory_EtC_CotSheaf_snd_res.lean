-- Prove2me | Theorems.hex_8d.hex_ee.Thm_GlobalTheory_EtC_CotSheaf_snd_res
-- name    : GlobalTheory.EtC.CotSheaf.snd_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:54.047244+00:00
-- url     : https://prove2.me/theorems/8deea78e-0749-50a0-9fbd-99a1195f902c
-- title:
--   Cot Sheaf: snd res
-- statement:
--   The Cot Sheaf construction uses the snd res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L87-L89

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

theorem GlobalTheory.EtC.CotSheaf.snd_res {F : Spc} {U V W : Scheme.{0}} (k : W ⟶ V) (y : Sx (sch.obj U ⨯ F) p V) :
    Sx.map prod.snd (y.res k) = (Sx.map prod.snd y).res k := by sorry
