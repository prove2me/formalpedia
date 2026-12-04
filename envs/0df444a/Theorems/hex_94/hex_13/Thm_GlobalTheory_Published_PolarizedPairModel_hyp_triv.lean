-- Prove2me | Theorems.hex_94.hex_13.Thm_GlobalTheory_Published_PolarizedPairModel_hyp_triv
-- name    : GlobalTheory.Published.PolarizedPairModel.hyp_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:09.46286+00:00
-- url     : https://prove2.me/theorems/941396ae-23fb-502e-b9d9-fd2626f2514d
-- title:
--   Polarized Pair Model: hyp triv
-- statement:
--   The Polarized Pair Model construction uses the hyp triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L158-L161

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.Published.PolarizedPairModel.hyp_triv : (CG.mk (line (1 : HChar L))).IsRegAlg ∧
    PolarizedPair (line (1 : HChar L)) (GlobalTheory.GalOfCusp.quadChar L ^ 1) := by sorry
