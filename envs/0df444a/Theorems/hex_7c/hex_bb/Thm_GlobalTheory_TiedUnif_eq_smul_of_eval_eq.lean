-- Prove2me | Theorems.hex_7c.hex_bb.Thm_GlobalTheory_TiedUnif_eq_smul_of_eval_eq
-- name    : GlobalTheory.TiedUnif.eq_smul_of_eval_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:34:14.601398+00:00
-- url     : https://prove2.me/theorems/7cbbd205-9d2e-5441-8890-0c036186f15a
-- title:
--   Tied Unif: eq smul of eval eq
-- statement:
--   The Tied Unif construction uses the eq smul of eval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L52-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L52-L82

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}

theorem GlobalTheory.TiedUnif.eq_smul_of_eval_eq (H : HMod (MMap M)) (d : ℂ) (h : ∀ x y : H.H, inner ℂ x y = d * ipM M μ 𝓕 (H.e x) (H.e y))
    {v v' : M.Vec} (hv : IsUnitV v) (hv' : IsUnitV v') {x y : H.H} (hxy : H.e x v = H.e y v') :
    x = (∏ τ, ⟪(v τ : M.H τ), (v' τ : M.H τ)⟫_ℂ) • y ∧ ‖x‖ = ‖y‖ := by sorry
