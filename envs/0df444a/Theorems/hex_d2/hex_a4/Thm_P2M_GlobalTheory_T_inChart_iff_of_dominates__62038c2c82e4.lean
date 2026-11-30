-- Prove2me | Theorems.hex_d2.hex_a4.Thm_P2M_GlobalTheory_T_inChart_iff_of_dominates__62038c2c82e4
-- name    : P2M_GlobalTheory_T_inChart_iff_of_dominates__62038c2c82e4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:48:03.408734+00:00
-- url     : https://prove2.me/theorems/d2a4aaa3-0d45-5ea9-8f07-8f7c5eff6396
-- title:
--   P2 M Global Theory T in Chart iff of dominates  62038c2c82e4: P2 M Global Theory T in Chart iff of dominates  62038c2c82e4
-- statement:
--   The P2 M Global Theory T in Chart iff of dominates  62038c2c82e4 construction uses the P2 M Global Theory T in Chart iff of dominates  62038c2c82e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/InChartIffOfDominatesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/InChartIffOfDominatesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominates
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_d3.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_inChart_iff_of_dominates__62038c2c82e4 : ∀ (X X' : Scheme.{0}) (Ω G : Type) [Field Ω] [Field G] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ξ' : Spec (CommRingCat.of G) ⟶ X') (f : X' ⟶ X) (i : Ω →+* G) (κ : Type) (x : κ → Ω), CoordTie ℤ ξ x → IsCptGen ξ' → GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i → ∀ (p' : Cpt ξ') (c₁ : κ) (h : genPt ξ ⤳ f p'.1), InChart ξ x c₁ ⟨f p'.1, h⟩ ↔ InChart ξ' (fun k => i (x k)) c₁ p' := by sorry

alias «GlobalTheory».«T».«inChart_iff_of_dominates'» := P2M_GlobalTheory_T_inChart_iff_of_dominates__62038c2c82e4
