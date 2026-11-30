-- Prove2me | Theorems.hex_c9.hex_04.Thm_GlobalTheory_CompanionTheory_ParIndReindex_leviEmb_reindex
-- name    : GlobalTheory.CompanionTheory.ParIndReindex.leviEmb_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:39.75662+00:00
-- url     : https://prove2.me/theorems/c904efee-23d6-591f-91df-ab8d8169b32c
-- title:
--   Par Ind Reindex: levi Emb reindex
-- statement:
--   The Par Ind Reindex construction uses the levi Emb reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InductionReindexEquiv.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InductionReindexEquiv.lean#L167-L174

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Definitions.hex_69.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InductionReindexEquiv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.CompanionTheory.SmGLBridge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParIndReindex
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} [Fintype α] [LinearOrder α] [Fintype n] [DecidableEq n]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {N : ℕ}

theorem GlobalTheory.CompanionTheory.ParIndReindex.leviEmb_reindex (e : (Σ i, m i) ≃ n) (ι : n ≃ Fin N) (g : Levi k m) :
    glReindex ι (leviEmb k e g) = leviEmb k (e.trans ι) g := by sorry
