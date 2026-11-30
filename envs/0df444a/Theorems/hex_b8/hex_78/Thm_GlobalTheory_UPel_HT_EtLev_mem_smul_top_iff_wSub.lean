-- Prove2me | Theorems.hex_b8.hex_78.Thm_GlobalTheory_UPel_HT_EtLev_mem_smul_top_iff_wSub
-- name    : GlobalTheory.UPel.HT.EtLev.mem_smul_top_iff_wSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:21.995798+00:00
-- url     : https://prove2.me/theorems/b8783a0a-13c3-568b-8810-553a46eb189b
-- title:
--   Et Lev: mem smul top iff w Sub
-- statement:
--   The Et Lev construction uses the mem smul top iff w Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalResidueTensorInjective.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalResidueTensorInjective.lean#L11-L29

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_5d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
import Definitions.hex_b6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEqStatement
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegersStatement
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev

theorem GlobalTheory.UPel.HT.EtLev.mem_smul_top_iff_wSub {p : ℕ} [Fact p.Prime] (D : Datum p) (w0 : Ideal (𝓞 D.F)) (r : ℕ) (x : D.La) :
    letI : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O)
    x ∈ (w0 ^ r) • (⊤ : Submodule (𝓞 D.F) D.La) ↔ x ∈ wSub D w0 r := by sorry
