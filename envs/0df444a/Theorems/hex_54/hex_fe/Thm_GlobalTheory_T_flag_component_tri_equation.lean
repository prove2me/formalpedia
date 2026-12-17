-- Prove2me | Theorems.hex_54.hex_fe.Thm_GlobalTheory_T_flag_component_tri_equation
-- name    : GlobalTheory.T.flag_component_tri_equation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:48:18.746597+00:00
-- url     : https://prove2.me/theorems/54fee088-2cc7-5194-95f3-ea0d0218a66d
-- title:
--   T: flag component tri equation
-- statement:
--   The T construction uses the flag component tri equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentTriEquationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentTriEquationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquation
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_component_tri_equation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (F : Type) [Field F] (e : F ≃+* c.F) (Y : FlagCpt Z e), TriEqn Y := by sorry
