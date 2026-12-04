-- Prove2me | Theorems.hex_6e.hex_c1.Thm_Formalism_IndefR_Seed_Frm_T_notMem_of_typePlaces
-- name    : Formalism.IndefR.Seed.Frm.T_notMem_of_typePlaces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:15:14.545388+00:00
-- url     : https://prove2.me/theorems/6ec1fe13-aad1-56c4-90da-4902dfdc4c4a
-- title:
--   Frm: T not Mem of type Places
-- statement:
--   The Frm construction uses the T not Mem of type Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L330-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L330-L403

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Seed.Frm.T_notMem_of_typePlaces {pb : Fin 2 → 𝓞 D.host.E} {Pg : Finset (Pl D.host.E)}
    (h : Formalism.IndefR.Lev.IsTypePlaces (D := D) D.host.g pb Pg) :
    ∀ PP ∈ Pg, ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := by sorry
