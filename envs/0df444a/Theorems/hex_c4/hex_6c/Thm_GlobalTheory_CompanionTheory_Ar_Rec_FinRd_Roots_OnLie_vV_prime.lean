-- Prove2me | Theorems.hex_c4.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_OnLie_vV_prime
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnLie.vV_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:40:48.486494+00:00
-- url     : https://prove2.me/theorems/c46c877d-8378-5c9e-ab82-b365205c2d4a
-- title:
--   On Lie: v V prime
-- statement:
--   The On Lie construction uses the v V prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameTotalBound.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameTotalBound.lean#L142-L147

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_a2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SandwichPointOverFieldExtStatement
import Definitions.hex_3a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PRootsOfUnityValuation
import Definitions.hex_e5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameTotalBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H}
  {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnLie.vV_prime {p : ℕ} [Fact p.Prime] {la : HeightOneSpectrum (𝓞 c.F)} (hla : (p : 𝓞 c.F) ∈ la.asIdeal)
    {T : CDVR} {io : c.F →+* T.Fr} {e : ℕ} (hov : OverLa la T.V io e) :
    vV T.V (algebraMap T.V T.Fr (p : T.V)) = (e : ℤ) * ramOverZ la := by sorry
