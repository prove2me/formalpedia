-- Prove2me | Theorems.hex_d7.hex_7b.Thm_GlobalTheory_T_iwasawa_decomposition_adelic_SL2
-- name    : GlobalTheory.T.iwasawa_decomposition_adelic_SL2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T20:51:25.222883+00:00
-- url     : https://prove2.me/theorems/d77b8032-a52d-4960-a4be-de0f678717f2
-- title:
--   T: iwasawa decomposition adelic SL2
-- statement:
--   The T construction uses the iwasawa decomposition adelic SL2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/IwasawaDecompositionAdelicSL2Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/IwasawaDecompositionAdelicSL2Statement.lean#L7-L8

import Mathlib
import Definitions.hex_9e.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IwasawaDecompositionAdelicSL2
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_ad.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IwasawaDecompositionAdelicSL2Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_decomposition_adelic_SL2 : ∀ (F : Type) [Field F] [NumberField F], ∀ b : F, ∃ (y : A F) (a : (A F)ˣ) (k : SL(2, A F)), (∀ i j, k i j ∈ Oh F) ∧ wMat * nMat (algebraMap F (A F) b) = nMat y * mMat a * k ∧ (fun x => (a : A F) * x) '' Oh F = {x | x ∈ Oh F ∧ algebraMap F (A F) b * x ∈ Oh F} := by sorry
