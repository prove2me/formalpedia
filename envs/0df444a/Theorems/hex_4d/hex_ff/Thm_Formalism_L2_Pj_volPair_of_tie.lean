-- Prove2me | Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_volPair_of_tie
-- name    : Formalism.L2.Pj.volPair_of_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:16:46.912773+00:00
-- url     : https://prove2.me/theorems/4dff5f10-8edc-473e-b793-adb1dbf34c19
-- title:
--   Pj: vol Pair of tie
-- statement:
--   The Pj construction uses the vol Pair of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ReadQuot.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ReadQuot.lean#L15-L21

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.volPair_of_tie (hT : VolTieG D) (V : HSp D) (hs : V.SigOK) : ∃ p : Measure (GA D V) × Set (GA D V), IsVolPair D V p.1 p.2 := by sorry
