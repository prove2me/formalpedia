-- Prove2me | Theorems.hex_c8.hex_14.Thm_GlobalTheory_PointLattice_mem_latS_of_integral
-- name    : GlobalTheory.PointLattice.mem_latS_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:13:23.190441+00:00
-- url     : https://prove2.me/theorems/c814e52e-9c4b-5d2a-9ea8-578b21ebd312
-- title:
--   Point Lattice: mem lat S of integral
-- statement:
--   The Point Lattice construction uses the mem lat S of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointLatticeIntersectionSelfDualProperties.lean#L57-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointLatticeIntersectionSelfDualProperties.lean#L57-L96

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointLattice
open Formalism.UG Formalism.UG.P IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (σ : E →ₐ[F] E) (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E))
  (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, hform (σ : E →+* E) J y x ∈ (algebraMap (𝓞 E) E).range)
include hdual

theorem GlobalTheory.PointLattice.mem_latS_of_integral (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤) (z : n → 𝒜)
    (hz : ∀ w ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮 Λ,
      hform (sigR σ (FiniteAdeleRing (𝓞 F) F)) (J.map ι) w z ∈ 𝒮) :
    z ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮 Λ := by sorry
