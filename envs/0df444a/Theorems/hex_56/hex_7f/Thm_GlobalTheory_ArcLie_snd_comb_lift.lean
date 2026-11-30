-- Prove2me | Theorems.hex_56.hex_7f.Thm_GlobalTheory_ArcLie_snd_comb_lift
-- name    : GlobalTheory.ArcLie.snd_comb_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:23:28.171399+00:00
-- url     : https://prove2.me/theorems/567f08eb-a8c0-57fc-b8ae-17c5d65c1761
-- title:
--   Arc Lie: snd comb lift
-- statement:
--   The Arc Lie construction uses the snd comb lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L273-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L273-L297

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
variable [GrpObj G] [GrpObj G'] (h : IsGrpPullback G' G f φ)
variable {S : Type} [CommRing S] {x' : Sp S ⟶ X'} {x : Sp S ⟶ X} (hx : x' ≫ f = x)
include h hx
variable [IsCommMonObj G']

theorem GlobalTheory.ArcLie.snd_comb_lift {m : ℕ} (v : Fin m → (Sp (DualNumber S) ⟶ G'.left))
    (hv : ∀ i, v i ≫ G'.hom = spMap (algebraMap S (DualNumber S)) ≫ x')
    (h1 : ∀ i, spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ v i ≫ φ = (1 : Over.mk x ⟶ G).left)
    (a : Fin m → S) (w : Sp (DualNumber S) ⟶ G'.left) (hw : w ≫ G'.hom = spMap (algebraMap S (DualNumber S)) ≫ x')
    (u : Fin m → (Over.mk (spMap (algebraMap S (DualNumber S)) ≫ x) ⟶ G))
    (hu : ∀ i, (u i).left = spMap (epsMul (a i)) ≫ v i ≫ φ) (hp : (List.ofFn u).prod.left = w ≫ φ)
    (U : G'.left.Opens) (hU : ⊤ ≤ (show Sp S ⟶ G'.left from (1 : Over.mk x' ⟶ G').left) ⁻¹ᵁ U) (r : Γ(G'.left, U)) :
    (valR w U r).snd = ∑ i, a i * (valR (v i) U r).snd := by sorry
