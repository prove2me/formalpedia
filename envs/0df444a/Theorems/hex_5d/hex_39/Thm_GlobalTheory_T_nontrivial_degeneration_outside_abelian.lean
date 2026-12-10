-- Prove2me | Theorems.hex_5d.hex_39.Thm_GlobalTheory_T_nontrivial_degeneration_outside_abelian
-- name    : GlobalTheory.T.nontrivial_degeneration_outside_abelian
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:17:48.432458+00:00
-- url     : https://prove2.me/theorems/5d39ff7d-b8bb-5b58-9fe7-08635889a834
-- title:
--   T: nontrivial degeneration outside abelian
-- statement:
--   The T construction uses the nontrivial degeneration outside abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialDegenerationOutsideAbelianStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialDegenerationOutsideAbelianStatement.lean#L10-L11

import Mathlib
import Definitions.hex_eb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelian
import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nontrivial_degeneration_outside_abelian : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : CDVR) (y : Sp T.V ⟶ Y.X) (t : SAB H (Sp T.V)) (_ : SABMap t Y.t y) (P : PELUnif (maximalIdeal T.V) t), y (closedPoint T.V) ∉ abLocus Y.t.G → Nontrivial P.D.toPre.X := by sorry
