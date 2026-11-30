-- Prove2me | Theorems.hex_d5.hex_e1.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_single_subst__df65eb2f3cc1
-- name    : P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_single_subst__df65eb2f3cc1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:36.516365+00:00
-- url     : https://prove2.me/theorems/d5e144a8-4ba5-51b7-befc-36e555a7a427
-- title:
--   P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff single subst  df65eb2f3cc1: P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff single subst  df65eb2f3cc1
-- statement:
--   The P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff single subst  df65eb2f3cc1 construction uses the P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff single subst  df65eb2f3cc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L111-L115

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_ef.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegreeOneStatement
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {S : Type} [CommRing S] {d : ℕ}
open MvPowerSeries Formalism.FG.SolveVAux

theorem P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_single_subst__df65eb2f3cc1 {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (a : σ → MvPowerSeries τ S) (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ S) (t : τ) :
    coeff (Finsupp.single t 1) (subst a f) =
      ∑ s, coeff (Finsupp.single s 1) f * coeff (Finsupp.single t 1) (a s) := by sorry

alias «Formalism».«MainNotions».«ModuliIntegralCharts».«H1».«LinEig».«coeff_single_subst'» := P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_single_subst__df65eb2f3cc1
