-- Prove2me | Theorems.hex_c4.hex_50.Thm_GlobalTheory_EtC_CotSheaf_prod_ext
-- name    : GlobalTheory.EtC.CotSheaf.prod_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:51.077473+00:00
-- url     : https://prove2.me/theorems/c450f04c-0f8e-5499-bf63-8b4e5ee6d143
-- title:
--   Cot Sheaf: prod ext
-- statement:
--   The Cot Sheaf construction uses the prod ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L49-L51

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

theorem GlobalTheory.EtC.CotSheaf.prod_ext {A B : Spc} {V : Scheme.{0}} {y y' : Sx (A ⨯ B) p V} (h1 : Sx.map prod.fst y = Sx.map prod.fst y')
    (h2 : Sx.map prod.snd y = Sx.map prod.snd y') : y = y' := by sorry
