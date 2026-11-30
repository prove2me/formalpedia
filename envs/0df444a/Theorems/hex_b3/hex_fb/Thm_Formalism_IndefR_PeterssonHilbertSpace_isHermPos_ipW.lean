-- Prove2me | Theorems.hex_b3.hex_fb.Thm_Formalism_IndefR_PeterssonHilbertSpace_isHermPos_ipW
-- name    : Formalism.IndefR.PeterssonHilbertSpace.isHermPos_ipW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:48.78328+00:00
-- url     : https://prove2.me/theorems/b3fbeda7-a412-5611-b740-fa7f076e3c6e
-- title:
--   Petersson Hilbert Space: is Herm Pos ip W
-- statement:
--   The Petersson Hilbert Space construction uses the is Herm Pos ip W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PeterssonHilbertSpace.lean#L221-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PeterssonHilbertSpace.lean#L221-L231

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V))
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (J : Set (GA D V)) (χ : GA D V → ℂ)

theorem Formalism.IndefR.PeterssonHilbertSpace.isHermPos_ipW {W : HSp D}
    {κ : ∀ τ : D.what₂.Tau, Fin (W.sig (tauE D τ)).1 ⊕ Fin (W.sig (tauE D τ)).2 → ℤ}
    (M : DSModel W (parW W κ)) (μ : Measure (GA D W)) (𝓕 : Set (GA D W)) (C : Submodule ℂ (MMap M))
    (hdim : ∀ τ, 0 < dimK _ _ (κ τ)) (h : IsHermPos C (ipM M μ 𝓕)) : IsHermPos C (ipW M μ 𝓕) := by sorry
