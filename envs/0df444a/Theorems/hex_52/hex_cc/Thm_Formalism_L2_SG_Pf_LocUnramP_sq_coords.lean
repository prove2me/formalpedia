-- Prove2me | Theorems.hex_52.hex_cc.Thm_Formalism_L2_SG_Pf_LocUnramP_sq_coords
-- name    : Formalism.L2.SG.Pf.LocUnramP.sq_coords
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:45:58.75567+00:00
-- url     : https://prove2.me/theorems/52cc1f8f-b0a0-5ee9-b8ba-9146b668ed3b
-- title:
--   Loc Unram P: sq coords
-- statement:
--   The Loc Unram P construction uses the sq coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L391-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L391-L403

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)

theorem Formalism.L2.SG.Pf.LocUnramP.sq_coords (θ : D.host.E) (tr nm : 𝓞 D.host.F)
    (htr : ((tr : D.host.F) : D.host.E) = θ + D.conjF θ) (hnm : ((nm : D.host.F) : D.host.E) = θ * D.conjF θ)
    (a b : (D.s.atP p).Fp) :
    (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a + algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ) *
      (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a + algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ) =
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (a ^ 2 - b ^ 2 * (D.s.atP p).ιF (nm : D.host.F)) +
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (2 * a * b + b ^ 2 * (D.s.atP p).ιF (tr : D.host.F)) *
        (D.s.atP p).ιE θ := by sorry
