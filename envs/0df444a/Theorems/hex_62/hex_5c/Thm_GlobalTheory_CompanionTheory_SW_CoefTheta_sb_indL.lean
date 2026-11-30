-- Prove2me | Theorems.hex_62.hex_5c.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_sb_indL
-- name    : GlobalTheory.CompanionTheory.SW.CoefTheta.sb_indL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:18:24.300803+00:00
-- url     : https://prove2.me/theorems/625cdc75-149e-52c1-b448-165078f5cd90
-- title:
--   Coef Theta: sb ind L
-- statement:
--   The Coef Theta construction uses the sb ind L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L263-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L263-L299

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefTheta
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.CoefTheta.sb_indL (hT2 : T2Space (A F)) (hOc : IsCompact (Oh F)) (hOo : IsOpen (Oh F)) {a : ℕ} (ha : 0 < a) :
    SB (indL a : (ι → A F) → ℂ) := by sorry
