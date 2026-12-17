-- Prove2me | Theorems.hex_87.hex_7a.Thm_RootFieldNumerics_Rig_side
-- name    : RootFieldNumerics.Rig.side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:18:31.454119+00:00
-- url     : https://prove2.me/theorems/877ae0bf-9f77-52cb-9bad-6fbcae79e467
-- title:
--   Rig: side
-- statement:
--   The Rig construction uses the side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GenRigidOf.lean#L39-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GenRigidOf.lean#L39-L90

import Definitions.hex_99.hex_f8.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemFlagOfRel
import Definitions.hex_7c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_OfForall
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_81.hex_8a.Thm_RootFieldNumerics_Rig_Ev_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Rig
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y ∅ y}

theorem RootFieldNumerics.Rig.side (hF : FrameVals) (hG : Top.Given) (hD : 1 ≤ D.p + D.q) (Fl : 𝔐.Flag) (s : CMType H ⊕ CMType H)
    {z : Sp ℂ ⟶ 𝔐.X} {p : Sp ℂ ⟶ Y.X} (hp : z ≫ 𝔐.f = p) (hz : 𝔐.Interior z) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Mp : LieModel Y.t.G p V) {cs : Fin (labelRk D s) → Fl.Li₀} {α ω : Fin (labelRk D s) → V}
    (hα : ∀ i, Fl.M₀.ValAt p (cs i) (Mp.pt (α i))) (ha : (𝔐.V s).IsFrameAt (fun i => Fl.j (cs i)) ⟨centre z, 𝔐.all _⟩)
    {b : Fin (labelRk D s) → 𝔐.Li} (hb : (𝔐.V s).IsFrameAt b ⟨centre z, 𝔐.all _⟩)
    {v : Fin (labelRk D s) → (epsAt z ⟶ 𝔐.t.G)} (hv : ∀ i, 𝔐.M.ValAt z (b i) (v i))
    (hω : ∀ i, (v i).left ≫ 𝔐.m.φ = (Mp.pt (ω i)).left) {u : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) Ω}
    {uz : Fin (labelRk D s) → Fin (labelRk D s) → ℂ} (hu : ∀ i k, ValAt 𝔐.ξ z (u i k) (uz i k))
    (hfl : ∀ k, flagStep Ω b k = flagStep Ω (fun k => ∑ i, u i k • Fl.j (cs i)) k) :
    LinearIndependent ℂ α ∧ ∀ k : Fin (labelRk D s), ∑ i, uz i k • α i ∈ flagStep ℂ ω (k + 1) := by sorry
