-- Prove2me | Theorems.hex_68.hex_29.Thm_GlobalTheory_FrameEquiv_LatMove_rational_matrix_isRatOf
-- name    : GlobalTheory.FrameEquiv.LatMove.rational_matrix_isRatOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:55:25.375221+00:00
-- url     : https://prove2.me/theorems/68291e81-0878-5d68-9a1e-b3e5fc707c59
-- title:
--   Lat Move: rational matrix is Rat Of
-- statement:
--   The Lat Move construction uses the rational matrix is Rat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixIsRatOf.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixIsRatOf.lean#L15-L27

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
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
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.LatMove

theorem GlobalTheory.FrameEquiv.LatMove.rational_matrix_isRatOf {D : D7} (V : HSp D) (δ : GA D V) (hδ : δ ∈ GQ V) (τ : D.host.E →+* ℂ)
    (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (hθ : Formalism.MainNotions.StandardLattice.IsInfEmb τ θ)
    (δ₁ : GL (Fin V.rank) D.host.E) (h₁ : archM V θ δ = δ₁.1.map τ) : GlobalTheory.Ker.IsRatOf V δ₁ δ := by sorry
