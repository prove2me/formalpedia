-- Prove2me | Theorems.hex_5f.hex_dc.Thm_Formalism_IndefR_Mult_heckeLin_apply
-- name    : Formalism.IndefR.Mult.heckeLin_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:39:33.074176+00:00
-- url     : https://prove2.me/theorems/5fdcbaec-4b28-58e1-927e-4aeaf5e567d5
-- title:
--   Mult: hecke Lin apply
-- statement:
--   The Mult construction uses the hecke Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ScalarOnPartsFull.lean#L321-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ScalarOnPartsFull.lean#L321-L322

import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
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
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
attribute [instance] DSModel.nacg DSModel.ips
variable {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))

theorem Formalism.IndefR.Mult.heckeLin_apply (R : Finset (GA D V)) (F : GA D V → ℂ) (g : GA D V) :
    heckeLin V R F g = ∑ γ ∈ R, F (g * γ) := by sorry
