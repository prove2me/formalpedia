-- Prove2me | Theorems.hex_bf.hex_96.Thm_GlobalTheory_IsoTriv_nabSt_of
-- name    : GlobalTheory.IsoTriv.nabSt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:24:31.644569+00:00
-- url     : https://prove2.me/theorems/bf960630-d4fb-53d7-94d6-b7dbbe234268
-- title:
--   Iso Triv: nab St of
-- statement:
--   The Iso Triv construction uses the nab St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaOperatorFrameSeriesOfSteps.lean#L99-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaOperatorFrameSeriesOfSteps.lean#L99-L112

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_ff.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv
open NumberField IsDedekindDomain MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.LawLog GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns

theorem GlobalTheory.IsoTriv.nabSt_of : InvDerSt → LinSt → FrameSt → NabSt := by sorry
