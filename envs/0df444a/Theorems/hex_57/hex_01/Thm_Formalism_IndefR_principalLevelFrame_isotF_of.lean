-- Prove2me | Theorems.hex_57.hex_01.Thm_Formalism_IndefR_principalLevelFrame_isotF_of
-- name    : Formalism.IndefR.principalLevelFrame.isotF_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:09.784409+00:00
-- url     : https://prove2.me/theorems/57013564-9a9d-5b2a-8216-f96756f7c71d
-- title:
--   principal Level Frame: isot F of
-- statement:
--   The principal Level Frame construction uses the isot F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L129-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L129-L173

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostF
variable {D : Formalism.BasicNotions.D7} {n : ℕ}
variable {Y W : Formalism.BasicNotions.TH.HSp D} {SpY SpW : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
open Classical

theorem Formalism.IndefR.principalLevelFrame.isotF_of (PY : RowPsi Y n) (MY : Mult.DSModel Y SpY) (JY : Bool → Set (GA D Y)) (χY : Bool → GA D Y → ℂ)
    (eY : Bool → (GA D Y → ℂ) →ₗ[ℂ] (GA D Y → ℂ)) (PW : RowPsi W n) (MW : Mult.DSModel W SpW) (JW : Set (GA D W))
    (χW : GA D W → ℂ) (eW : (GA D W → ℂ) →ₗ[ℂ] (GA D W → ℂ)) {μ : Measure (GA D W)} {𝓕 : Set (GA D W)}
    (hD : IsotDecomp θ PW MW JW χW eW μ 𝓕)
    (hp : PeterssonHilbertSpace.IsHermPos (Mult.goodPart θ MW JW χW eW) (Mult.ipM MW μ 𝓕))
    (hocc : ∀ π, isotL θ PW MW JW χW eW π ≠ ⊥ → ∃ σ : FTR θ PY MY JY χY eY, (rowRepR θ σ).Iso π) :
    IsotF θ PY MY JY χY eY PW MW JW χW eW := by sorry
