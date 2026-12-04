-- Prove2me | Theorems.hex_83.hex_7f.Thm_GlobalTheory_FrameEquiv_Reindex_fund_reindex
-- name    : GlobalTheory.FrameEquiv.Reindex.fund_reindex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:54:26.852964+00:00
-- url     : https://prove2.me/theorems/837f8e30-99ae-50d6-b575-4deb5d087c2b
-- title:
--   Reindex: fund reindex
-- statement:
--   The Reindex construction uses the fund reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFormReindex.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFormReindex.lean#L46-L64

import Mathlib
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.Reindex
attribute [local instance] Over.cartesianMonoidalCategory
variable {g g' : ℕ}

theorem GlobalTheory.FrameEquiv.Reindex.fund_reindex (ε : Fin g' ≃ Fin g) {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (ψ : A ≃ A')
    (P : A →+ (Fin g → ℂ)) (P' : A' →+ (Fin g' → ℂ)) (h : ∀ a, P' (ψ a) = rho ε (P a)) {Fd : Set (Fin g' → ℂ)}
    (hF : IsAddFundamentalDomain P'.range Fd volume) : IsAddFundamentalDomain P.range (rho ε ⁻¹' Fd) volume := by sorry
