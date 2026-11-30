-- Prove2me | Theorems.hex_9e.hex_66.Thm_Formalism_L2_G_gatRec_step_frob
-- name    : Formalism.L2.G.gatRec_step_frob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:25:06.232806+00:00
-- url     : https://prove2.me/theorems/9e66412f-53e6-5d13-8d84-e404bbe77e60
-- title:
--   G: gat Rec step frob
-- statement:
--   The G construction uses the gat Rec step frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/GatRecStepFrob.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/GatRecStepFrob.lean#L54-L76

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Definitions.hex_22.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_GatRecStepFrob
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
variable (D : D7) (u : D.what₂.Word) {T : ℕ} (hg : GIdx D.host T p)
    (hS : HidaSetting p (orderOf (zH D.R.toFrame (hP D p))) W Qq O Kf ι σ j w) (r : ℕ)
    (L : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
    (I : LocId L p (nOrb (zH D.R.toFrame (hP D p))) W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ)
    (y : compL L p → UPts D.sp.cm.sig D.sp.gram0 (Formalism.L2.Herm.Af D.host.F)) (e : ℕ)
include hg

theorem Formalism.L2.G.gatRec_step_frob (v : Fin (gatRec D u (D.R.iota (hP D p)) hS r L I ψ y e).P.nV)
    (s : Fin ((gatRec D u (D.R.iota (hP D p)) hS r L I ψ y e).P.n' v))
    (P : Ideal (𝓞 D.host.E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (τ : D.host.E ≃ₐ[ℚ] D.host.E)
    (hτ : IsArithFrobAt ℤ τ P) :
    ((D.eTau (gatRec_pos D u _ hS r L I ψ y e ⟨v, posAdd s 1⟩) : D.R.Psi) : D.R.GG) =
      ((D.eTau (gatRec_pos D u _ hS r L I ψ y e ⟨v, s⟩) : D.R.Psi) : D.R.GG) *
        D.host.galE τ * D.R.cc := by sorry
