-- Prove2me | Theorems.hex_6b.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:35.70888+00:00
-- url     : https://prove2.me/theorems/6b2fae10-75d7-5f26-999b-79b0ab48b59c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename mem m Ideal Over 71ac475c55b5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename mem m Ideal O
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename mem m Ideal Over 71ac475c55b5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename mem m Ideal Over 71ac475c55b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurves.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurves.lean#L14-L30

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5 (S : Type) [CommRing S] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
    [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) {x : Fin (N + 1) → Ω}
    (hx : x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) {f : NumbersDVR.MRing (fun _ : Unit => Fin (N + 1)) S}
    (hf : f ∈ mIdealOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) :
    rename (fun p : (Σ _ : Unit, Fin (N + 1)) => (⟨k₀, e.symm p.2⟩ : Σ k, ι k)) f ∈ mIdealOver S y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«rename_mem_mIdealOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5
