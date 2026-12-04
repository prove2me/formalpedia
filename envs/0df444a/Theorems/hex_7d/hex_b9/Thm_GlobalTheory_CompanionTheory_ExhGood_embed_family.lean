-- Prove2me | Theorems.hex_7d.hex_b9.Thm_GlobalTheory_CompanionTheory_ExhGood_embed_family
-- name    : GlobalTheory.CompanionTheory.ExhGood.embed_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:46:15.426293+00:00
-- url     : https://prove2.me/theorems/7db9227b-cecb-551a-9a30-2c801706c30c
-- title:
--   Exh Good: embed family
-- statement:
--   The Exh Good construction uses the embed family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSnoc.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSnoc.lean#L38-L54

import Mathlib
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_9a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSnoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExhGood
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ExhGood.embed_family {N c : ℕ} (y : Fin 2 → IrrGL k) (v : Fin (c + 1) → IrrGL k) (t : Fin c → IrrGL k)
    (h0 : y 0 = v 0) (hs : ∀ i, v i.succ = t i) (hd : ∑ i, (y i).1 = N) (hv : ∑ i, (v i).1 = N)
    (ht : ∑ i, (t i).1 = (y 1).1) (g : (y 1).rep.IntertwiningMap (prodIrr t ht)) (hg : Function.Injective g) :
    ∃ F : (prodIrr y hd).IntertwiningMap (prodIrr v hv), Function.Injective F := by sorry
