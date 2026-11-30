-- Prove2me | Theorems.hex_78.hex_6c.Thm_GlobalTheory_Div_SuppIdele_snd_apply_mul
-- name    : GlobalTheory.Div.SuppIdele.snd_apply_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:57:06.728502+00:00
-- url     : https://prove2.me/theorems/786cae05-8db1-5c85-a7ae-11ead221ed44
-- title:
--   Supp Idele: snd apply mul
-- statement:
--   The Supp Idele construction uses the snd apply mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedIdeleEqLocalIdele.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedIdeleEqLocalIdele.lean#L8-L9

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_90.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedIdeleEqLocalIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.SuppIdele

theorem GlobalTheory.Div.SuppIdele.snd_apply_mul {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a b : AdeleRing (𝓞 K) K) : (a * b).2 v = a.2 v * b.2 v := by sorry
