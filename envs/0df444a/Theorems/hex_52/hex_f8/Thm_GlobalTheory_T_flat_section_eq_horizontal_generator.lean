-- Prove2me | Theorems.hex_52.hex_f8.Thm_GlobalTheory_T_flat_section_eq_horizontal_generator
-- name    : GlobalTheory.T.flat_section_eq_horizontal_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:34:42.926256+00:00
-- url     : https://prove2.me/theorems/52f805cd-36f9-5e0b-b495-0ac7e939e7db
-- title:
--   T: flat section eq horizontal generator
-- statement:
--   The T construction uses the flat section eq horizontal generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionEqHorizontalGeneratorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionEqHorizontalGeneratorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGenerator
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGeneratorStatement
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_section_eq_horizontal_generator : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (τ : GlobalTheory.AllWt.Psi A.H) (hτ : τ.1 ∈ ((s.U κ.σ₀).X k).Ψ), ∀ f ∈ GlobalTheory.AllWt.secZ s.Xo κ.c (GlobalTheory.AllWt.exOf S.Dw (GlobalTheory.FlatLine.flatWt S.Dw τ) 0), IsFlat (Φ.C k) τ.1 ((Φ.C k).val f) → ∃ b : ℂˣ, ∀ x ∈ ((s.U κ.σ₀).X k).dom, Formalism.L2.PjFree.rdU (s.U κ.σ₀) f k x = b * GlobalTheory.FlatLine.horizGen ⟨τ.1, hτ⟩ x := by sorry
