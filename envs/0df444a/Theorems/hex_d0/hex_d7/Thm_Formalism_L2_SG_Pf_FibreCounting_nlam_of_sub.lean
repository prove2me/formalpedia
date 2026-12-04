-- Prove2me | Theorems.hex_d0.hex_d7.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_of_sub
-- name    : Formalism.L2.SG.Pf.FibreCounting.nlam_of_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:04:27.249186+00:00
-- url     : https://prove2.me/theorems/d0d7e9f9-d4ac-5cab-8bcf-6b6b6be90dd2
-- title:
--   Fibre Counting: nlam of sub
-- statement:
--   The Fibre Counting construction uses the nlam of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L87-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L87-L131

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem Formalism.L2.SG.Pf.FibreCounting.nlam_of_sub {Λ : Submodule (𝓞 D.host.E) (VS D).V} {c c' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hA : IsAutLam (VS D) Λ c) (hA' : IsAutLam (VS D) Λ c') (hfix : ∀ a, c (F0.fvec a) = F0.fvec a)
    (hfix' : ∀ a, c' (F0.fvec a) = F0.fvec a) (hq : ∀ y ∈ perpS (VS D) F0.X, c y - c' y ∈ F0.X) :
    c⁻¹ * c' ∈ NLam Λ (lf D F0) := by sorry
