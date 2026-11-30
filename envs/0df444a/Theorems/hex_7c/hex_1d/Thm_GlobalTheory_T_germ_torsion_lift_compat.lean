-- Prove2me | Theorems.hex_7c.hex_1d.Thm_GlobalTheory_T_germ_torsion_lift_compat
-- name    : GlobalTheory.T.germ_torsion_lift_compat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:54:01.635531+00:00
-- url     : https://prove2.me/theorems/7c1d5609-6c85-5652-adfd-fc459c554186
-- title:
--   T: germ torsion lift compat
-- statement:
--   The T construction uses the germ torsion lift compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermTorsionLiftCompatStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermTorsionLiftCompatStatement.lean#L10-L11

import Mathlib
import Definitions.hex_35.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompat
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointCompositionStatement
import Definitions.hex_98.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.germ_torsion_lift_compat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (X0 : Scheme.{0}) (t : SAB H X0) (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d) (w : Fin d → k) (m : ℕ) (y : Tm x p ⟶ t.G), y = homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p → rQ t.G x p (g.x m) ≫ (lift (fst (Tm x p) t.G ≫ y) (snd (Tm x p) t.G)).left = (homAt x (jq w p m)).left ≫ (lift (jptG t x d g.x (p + m + 1) (0 : Fin 2)) (jptG t x d g.x (p + m + 1) (1 : Fin 2))).left := by sorry
