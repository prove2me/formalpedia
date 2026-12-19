-- Prove2me | Theorems.hex_a8.hex_a0.Thm_RootFieldNumerics_RF_exists_norms
-- name    : RootFieldNumerics.RF.exists_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:49.792794+00:00
-- url     : https://prove2.me/theorems/a8a061ed-57d0-50eb-9e1d-235db763075b
-- title:
--   RF: exists norms
-- statement:
--   The RF construction uses the exists norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L76-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L76-L111

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_3e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfParts
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfResolutionGagaStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatZeroFromResolutionAndGagaStatement
import Definitions.hex_55.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatFirstFromResolutionAndGagaStatement
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormulaStatement
import Definitions.hex_fc.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompatStatement
import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_4e.hex_77.Thm_GlobalTheory_ZJ_Core_Theta_exists_norms
import Theorems.hex_cd.hex_6b.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem RootFieldNumerics.RF.exists_norms (hG : Top.Given) (hFD : FlatDegree) (hP : PeriodOf) (hχ : ChiEx) (Xo : ∀ l : Level H, Moduli D l)
    (l : Level H) (c : Coeff l) [NumberField c.F] (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F))
    (U : Set ((Xo l).XF c)) (Z : CptOver Y U) (τ : CMType H) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (hp : 1 ≤ D.p)
    (hq : 1 ≤ D.q) (hU : IsClopen U) (hUi : IsIrreducible U) (hZ : Z.IsGeom) :
    ∃ (φ : FrameFn (Xo l) c) (N : LogNorms c.F), FlatOnModel Z τ.1 φ ∧ (∀ s, HasInfNorm U τ.1 φ s (N.inf s)) ∧
      (∀ s, N.inf (ComplexEmbedding.conjugate s) = N.inf s) ∧ (∀ p κ, HasFinNorm U τ.1 φ p κ (N.fin p κ)) ∧
      N.IsAdelic ∧ N.deg = ((D.p : ℝ) - D.q) / 2 *
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - Real.log (hostRd E) - hostLval H) := by sorry
