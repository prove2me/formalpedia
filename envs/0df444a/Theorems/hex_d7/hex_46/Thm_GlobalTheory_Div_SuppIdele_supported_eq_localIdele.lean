-- Prove2me | Theorems.hex_d7.hex_46.Thm_GlobalTheory_Div_SuppIdele_supported_eq_localIdele
-- name    : GlobalTheory.Div.SuppIdele.supported_eq_localIdele
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:57:04.513567+00:00
-- url     : https://prove2.me/theorems/d746caf8-e905-57c4-9a4e-5d0f940a5971
-- title:
--   Supp Idele: supported eq local Idele
-- statement:
--   The Supp Idele construction uses the supported eq local Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedIdeleEqLocalIdele.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedIdeleEqLocalIdele.lean#L11-L33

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

theorem GlobalTheory.Div.SuppIdele.supported_eq_localIdele : ∀ {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : Ideles K},
    IsSupportedAt K a v → ∃ x : (v.adicCompletion K)ˣ, (x : v.adicCompletion K) = (a : AdeleRing (𝓞 K) K).2 v ∧
      localIdele K v x = a := by sorry
