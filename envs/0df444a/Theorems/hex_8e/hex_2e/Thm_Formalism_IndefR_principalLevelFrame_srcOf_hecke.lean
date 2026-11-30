-- Prove2me | Theorems.hex_8e.hex_2e.Thm_Formalism_IndefR_principalLevelFrame_srcOf_hecke
-- name    : Formalism.IndefR.principalLevelFrame.srcOf_hecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:11:03.406219+00:00
-- url     : https://prove2.me/theorems/8e2ecb5d-8623-5554-9350-2c0e3ef8c576
-- title:
--   principal Level Frame: src Of hecke
-- statement:
--   The principal Level Frame construction uses the src Of hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L440-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L440-L461

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHost'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {M : Mult.DSModel V Sp} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)}

theorem Formalism.IndefR.principalLevelFrame.srcOf_hecke (P : RowPsi V n) (c : Mult.IxFull θ M J χ Sb e) {Pr : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ}
    {R : Finset (GA D V)} (hR : Mult.Hecke₂ V J χ Sb Pr d R) : Hecke₃ P R (srcOf P c) = c.1 Pr d • srcOf P c := by sorry
