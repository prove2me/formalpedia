-- Prove2me | Theorems.hex_bf.hex_c6.Thm_P2M_GlobalTheory_LiftLower_IsMultIP__b0e8cc52edcc
-- name    : P2M_GlobalTheory_LiftLower_IsMultIP__b0e8cc52edcc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:45:16.993075+00:00
-- url     : https://prove2.me/theorems/bfc66af1-f55f-5c4f-90b6-a68bdfb2b579
-- title:
--   P2 M Global Theory Lift Lower Is Mult IP  b0e8cc52edcc: P2 M Global Theory Lift Lower Is Mult IP  b0e8cc52edcc
-- statement:
--   The P2 M Global Theory Lift Lower Is Mult IP  b0e8cc52edcc construction uses the P2 M Global Theory Lift Lower Is Mult IP  b0e8cc52edcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsMultIPOfModel.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsMultIPOfModel.lean#L14-L33

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsMultIPOfModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
open GlobalTheory.LiftLower
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLower

theorem P2M_GlobalTheory_LiftLower_IsMultIP__b0e8cc52edcc {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {μ : Measure (GA D V)}
    {𝓕 : Set (GA D V)} (H : HMod (MMap M)) {N : ℂ} (h : ∀ x y, inner ℂ x y = N * ipM M μ 𝓕 (H.e x) (H.e y)) (x y : H.H) :
    ∃ c, IsMultIP M μ 𝓕 (H.e x) (H.e y) c := by sorry

alias «GlobalTheory».«LiftLower».«IsMultIP₂» := P2M_GlobalTheory_LiftLower_IsMultIP__b0e8cc52edcc
