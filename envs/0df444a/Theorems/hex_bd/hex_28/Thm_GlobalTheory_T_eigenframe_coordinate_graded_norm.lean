-- Prove2me | Theorems.hex_bd.hex_28.Thm_GlobalTheory_T_eigenframe_coordinate_graded_norm
-- name    : GlobalTheory.T.eigenframe_coordinate_graded_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:56:31.327201+00:00
-- url     : https://prove2.me/theorems/bd2824e5-0f74-512c-a2bc-1c2e58614efd
-- title:
--   T: eigenframe coordinate graded norm
-- statement:
--   The T construction uses the eigenframe coordinate graded norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenframeCoordinateGradedNormStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenframeCoordinateGradedNormStatement.lean#L17-L18

import Mathlib
import Definitions.hex_b6.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNorm
import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_6e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenframe_coordinate_graded_norm : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (x : Sp K ⟶ (Φ.C k).Y.X) (F : (Φ.C k).Y.Fn) (φ : κ.c.F →+* K) (xg : Sp K ⟶ s.T.Z.X) (gf : EigFrame s.T.Z φ xg) (a : K), (∀ τ i, grNorm s.T.Z.t xg (latDR s.T.Z.t xg) (gf.v τ) i = 1) → IsCoord (Φ.C k) x gf (expo S.Dw (drSym la)) F a → drAt Φ k la p x F = ‖a‖ := by sorry
