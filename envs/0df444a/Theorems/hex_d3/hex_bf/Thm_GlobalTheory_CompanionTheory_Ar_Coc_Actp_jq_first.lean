-- Prove2me | Theorems.hex_d3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Actp_jq_first
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Actp.jq_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:18.22863+00:00
-- url     : https://prove2.me/theorems/d3bf668f-5829-54fd-b84d-c135cb3c55b8
-- title:
--   Actp: jq first
-- statement:
--   The Actp construction uses the jq first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionJet.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionJet.lean#L105-L117

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_02.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUniqueStatement
import Definitions.hex_90.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTieAsm
import Definitions.hex_b7.hex_43.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FormalGroupLinearSecond
import Definitions.hex_39.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionJet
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Actp
open MvPolynomial
variable {k : Type} [Field k] {d : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Coc.Actp.jq_first (w : Fin d → k) (p m : ℕ) (f : MvPowerSeries (Fin 1 × Fin d) k) :
    jq w p m (Ideal.Quotient.mk _ (psIn d (p + m + 1) (![0] : Fin 1 → Fin 2) f)) =
      inL (k := k) (Jet k (Fin 1 × Fin d) m) p
        (jetSubstP p (fun q : Fin 1 × Fin d => C (w q.2) * X ()) (Ideal.Quotient.mk _ (psTrunc p f))) := by sorry
