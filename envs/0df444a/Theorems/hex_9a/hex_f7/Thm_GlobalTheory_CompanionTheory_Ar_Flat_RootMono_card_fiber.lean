-- Prove2me | Theorems.hex_9a.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RootMono_card_fiber
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RootMono.card_fiber
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:33.310136+00:00
-- url     : https://prove2.me/theorems/9af7f1c1-09ea-5d60-a266-7bbf3bd903f2
-- title:
--   Root Mono: card fiber
-- statement:
--   The Root Mono construction uses the card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArMonoAddSingle.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArMonoAddSingle.lean#L12-L26

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_35.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArMonoAddSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Flat.RootMono

theorem GlobalTheory.CompanionTheory.Ar.Flat.RootMono.card_fiber {α : Type*} [DecidableEq α] (l : List α) (c : α) :
    Fintype.card {i : Fin l.length // l.get i = c} = l.count c := by sorry
