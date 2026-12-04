-- Prove2me | Theorems.hex_8a.hex_44.Thm_GlobalTheory_FramedForms_stab_inj
-- name    : GlobalTheory.FramedForms.stab_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:38.370233+00:00
-- url     : https://prove2.me/theorems/8a44b239-f455-5e6f-95e1-d56c5a2160eb
-- title:
--   Framed Forms: stab inj
-- statement:
--   The Framed Forms construction uses the stab inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSmulOfDecoEq.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSmulOfDecoEq.lean#L38-L44

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_Col_GSD_stab_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.FramedForms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.FramedForms.stab_inj (p : DecoF E n ST SG Q) {a b : UF E n × GLG E n SG × GLQ E n Q}
    (ha : a • p = p) (hb : b • p = p) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by sorry
