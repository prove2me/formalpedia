-- Prove2me | Theorems.hex_bd.hex_b3.Thm_GlobalTheory_FlagAmple_PlkVal_value_gen
-- name    : GlobalTheory.FlagAmple.PlkVal.value_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:01:02.480421+00:00
-- url     : https://prove2.me/theorems/bdb3beff-41c1-5335-94f3-0d1d767b940e
-- title:
--   Plk Val: value gen
-- statement:
--   The Plk Val construction uses the value gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerRegularImpliesGeneration.lean#L187-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerRegularImpliesGeneration.lean#L187-L233

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGeneration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkVal
open GlobalTheory.FlagAmple.PlkLoc GlobalTheory.ProjSpace GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.FlagBundle GlobalTheory.FlagEmb GlobalTheory.QCoh.Qcqs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}

theorem GlobalTheory.FlagAmple.PlkVal.value_gen (C : FlagCpt Z e) (U : C.Y.X.Opens) (B : Mat Dw.mult C.Y.Fn) (x : Step Dw)
    (hreg : ∀ q, ∀ z ∈ U, (-detDiv C x.1 (x.2.1 : ℕ)).RegularAt z (plkFn B x q))
    (ht : ⨆ q, nonzeroLocus (plkSec C U B x q) = ⊤) {R K : Type} [CommRing R] [Field K]
    (f : U.toScheme ⟶ Sp R) (a : Sp K ⟶ U.toScheme) (c : R →+* K) (hac : a ≫ f = spMap c) (y : C.Y.X)
    (ψ : C.Y.X.presheaf.stalk y →+* K) (P : Mat Dw.mult (C.Y.X.presheaf.stalk y)) (T : Mat Dw.mult C.Y.Fn)
    (hay : a ≫ U.ι = spMap ψ ≫ stalkPt C.Y y) (hP : ∀ τ, IsUnit (P τ).det)
    (hB : B = T * P.map (algebraMap (C.Y.X.presheaf.stalk y) C.Y.Fn)) (hT : ∀ τ i l, i < l → T τ i l = 0)
    (hTd : ∀ τ i, ∃ u : C.Y.Fnˣ, T τ i i = u ∧ (C.gr τ i).IsEqn y u) :
    ∃ hv, a ≫ toProj f (plkSec C U B x) ht = pt c (plkFn (P.map ψ) x) hv := by sorry
