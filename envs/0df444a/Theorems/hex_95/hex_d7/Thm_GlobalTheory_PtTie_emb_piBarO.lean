-- Prove2me | Theorems.hex_95.hex_d7.Thm_GlobalTheory_PtTie_emb_piBarO
-- name    : GlobalTheory.PtTie.emb_piBarO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:25:03.167312+00:00
-- url     : https://prove2.me/theorems/95d71b86-0e94-59cd-8f48-7f67f40f8ba6
-- title:
--   Pt Tie: emb pi Bar O
-- statement:
--   The Pt Tie construction uses the emb pi Bar O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EmbEqOfInPsi.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EmbEqOfInPsi.lean#L56-L61

import Mathlib
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsInPsiIEEqEmbK
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
noncomputable section
open GlobalTheory GlobalTheory.PtTie

theorem GlobalTheory.PtTie.emb_piBarO {D : D7} (EX : ErrX D) (i : Fin 2) (τ : D.host.E →+* ℂ) :
    τ ((piBarO EX i : 𝓞 D.host.E) : D.host.E) = starRingEnd ℂ (τ ((EX.piG i : 𝓞 D.host.E) : D.host.E)) := by sorry
