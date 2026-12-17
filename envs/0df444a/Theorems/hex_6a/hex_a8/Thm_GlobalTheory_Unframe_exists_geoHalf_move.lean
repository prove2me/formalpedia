-- Prove2me | Theorems.hex_6a.hex_a8.Thm_GlobalTheory_Unframe_exists_geoHalf_move
-- name    : GlobalTheory.Unframe.exists_geoHalf_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:16:23.127481+00:00
-- url     : https://prove2.me/theorems/6aa836e4-8448-5bce-bc5d-ff2528b86b25
-- title:
--   Unframe: exists geo Half move
-- statement:
--   The Unframe construction uses the exists geo Half move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGeoHalfMove.lean#L90-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGeoHalfMove.lean#L90-L100

import Mathlib
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FramePinSmul
import Definitions.hex_d7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricHalfRealisationGeometricAction
import Definitions.hex_c3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricHalfCoreFormsUniformisationIntegral
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_b2.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PbEqOfPins
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_7c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeoHalfMove
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_f4.hex_a5.Thm_PI_UnitaryGroupMassFormula_UsCost_GrothendieckCommutativity_moveR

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.Unframe
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HeckeSup GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [iA : Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
variable (B : GeoHalf T R fun _ => 1) (c' : ∀ (j : ℕ) (σ : T.Q.c.F →+* ℂ), (T.U j σ).Comp → ℂ)
  (w : Fin D.R.m → (T.Q.c.F →+* ℂ) → G)
variable {B c' w}
set_option maxHeartbeats 3200000

theorem GlobalTheory.Unframe.exists_geoHalf_move (hL : LawsJ (setCE T c')) (hI : InGeo B) (hK : ∀ i, ActKeeps (κ := B.κ) B.O i) (hM : Moves B c' w)
    (hF : @Fired D G _ _ Pl0 T0 A (setCE T c') iA R B.κ B.v₀ B.O fun _ => 1) :
    ∃ B' : @GeoHalf D G _ _ Pl0 T0 A (setCE T c') iA (moveR R (overEmb T w)) fun _ => 1,
      @GeoHalf.v₀ D G _ _ Pl0 T0 A (setCE T c') iA _ _ B' = B.v₀ := by sorry
