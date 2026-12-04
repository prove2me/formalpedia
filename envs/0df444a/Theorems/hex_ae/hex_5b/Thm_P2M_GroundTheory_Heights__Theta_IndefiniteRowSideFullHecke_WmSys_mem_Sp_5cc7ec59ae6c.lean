-- Prove2me | Theorems.hex_ae.hex_5b.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_mem_Sp_5cc7ec59ae6c
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_mem_Sp_5cc7ec59ae6c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:56.791864+00:00
-- url     : https://prove2.me/theorems/ae5b91ef-c0bf-5b3d-a6e1-eafbbb21edfa
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys mem Sp 5cc7ec59ae6c: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys mem Sp 5cc7ec59ae6c
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys mem Sp 5cc7ec59ae6c construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys mem Sp 5cc7ec59ae6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L159-L160

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_mem_Sp_5cc7ec59ae6c {ω : LinearMap.BilinForm R W} {g : W ≃ₗ[R] W} :
    g ∈ Sp ω ↔ ∀ w w', ω (g w) (g w') = ω w w' := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«mem_Sp» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_mem_Sp_5cc7ec59ae6c
