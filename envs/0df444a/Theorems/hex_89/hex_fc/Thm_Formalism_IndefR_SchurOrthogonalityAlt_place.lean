-- Prove2me | Theorems.hex_89.hex_fc.Thm_Formalism_IndefR_SchurOrthogonalityAlt_place
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:42.181158+00:00
-- url     : https://prove2.me/theorems/89fc1a4d-9345-5b75-90c9-cebfb224591a
-- title:
--   Schur Orthogonality Alt: place
-- statement:
--   The Schur Orthogonality Alt construction uses the place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L468-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L468-L535

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (M : DSModel V S)
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {M θ} {J : Set (GA D V)} {χ : GA D V → ℂ} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
set_option maxHeartbeats 1000000
open Classical

theorem Formalism.IndefR.SchurOrthogonalityAlt.place (hSC : Formalism.IndefR.Leaf.SchurClosable) (hR : RightRegularUnitary V θ μ 𝓕)
    (hcl : ClosableInSquareIntegrable M θ μ 𝓕) (hθ : IsInfFam θ) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
    {T T' : MMap M} (hT : GoodMap θ M μ 𝓕 T) (hT' : GoodMap θ M μ 𝓕 T') (τ : D.what₂.Tau) (v v' : M.Vec) :
    ∃ c : ℂ, ∀ x y : M.sm τ, ∫ g in 𝓕, star (T (Function.update v τ x) g) * T' (Function.update v' τ y) g ∂μ =
      c * ⟪(x : M.H τ), (y : M.H τ)⟫_ℂ := by sorry
