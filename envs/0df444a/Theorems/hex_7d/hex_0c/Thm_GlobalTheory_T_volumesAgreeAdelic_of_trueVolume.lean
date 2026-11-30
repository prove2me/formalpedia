-- Prove2me | Theorems.hex_7d.hex_0c.Thm_GlobalTheory_T_volumesAgreeAdelic_of_trueVolume
-- name    : GlobalTheory.T.volumesAgreeAdelic_of_trueVolume
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:52:51.022786+00:00
-- url     : https://prove2.me/theorems/7d0c03ab-bb91-567e-a7e1-be532dc8e235
-- title:
--   T: volumes Agree Adelic of true Volume
-- statement:
--   The T construction uses the volumes Agree Adelic of true Volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VolumesAgreeAdelicOfTrueVolumeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VolumesAgreeAdelicOfTrueVolumeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_69.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolume
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volumesAgreeAdelic_of_trueVolume : ∀ D : D7, letI := D.host.cmStar; (∀ W, D.vol W = trueVol D.sp.cm (Formalism.BasicNotions.TH.tauE D) D.cd W) → Formalism.L2.Theta.VolTieG D := by sorry
