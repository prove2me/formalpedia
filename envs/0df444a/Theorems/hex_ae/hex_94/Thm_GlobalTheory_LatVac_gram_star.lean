-- Prove2me | Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
-- name    : GlobalTheory.LatVac.gram_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:31:42.921037+00:00
-- url     : https://prove2.me/theorems/ae94dc89-e5eb-51b9-87d5-10eb457708ae
-- title:
--   Lat Vac: gram star
-- statement:
--   The Lat Vac construction uses the gram star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinTensMemLatO.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinTensMemLatO.lean#L76-L77

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac
variable {D : D7}

theorem GlobalTheory.LatVac.gram_star (S : HSp D) (i j : Fin S.rank) : star (S.gram i j) = S.gram j i := by sorry
