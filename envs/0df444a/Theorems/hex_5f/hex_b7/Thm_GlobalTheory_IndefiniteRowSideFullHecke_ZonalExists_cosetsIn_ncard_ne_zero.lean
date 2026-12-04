-- Prove2me | Theorems.hex_5f.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZonalExists_cosetsIn_ncard_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.cosetsIn_ncard_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:54.90056+00:00
-- url     : https://prove2.me/theorems/5fb78b1a-4eef-5c7b-b7eb-7f484b3bfc50
-- title:
--   Zonal Exists: cosets In ncard ne zero
-- statement:
--   The Zonal Exists construction uses the cosets In ncard ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L33-L36

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
open Formalism.UG
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.cosetsIn_ncard_ne_zero (hK : IsCommensurated K) (g : G) : (cosetsIn K g).ncard ≠ 0 := by sorry
