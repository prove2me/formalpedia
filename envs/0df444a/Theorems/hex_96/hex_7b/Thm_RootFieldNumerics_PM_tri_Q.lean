-- Prove2me | Theorems.hex_96.hex_7b.Thm_RootFieldNumerics_PM_tri_Q
-- name    : RootFieldNumerics.PM.tri_Q
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:38.392331+00:00
-- url     : https://prove2.me/theorems/967b089a-804b-5d78-9299-58404b00c220
-- title:
--   PM: tri Q
-- statement:
--   The PM construction uses the tri Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L127-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L127-L167

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM

theorem RootFieldNumerics.PM.tri_Q {p q : ℕ} {Q Q' : Matrix (Fin q) (Fin (p + q)) ℂ} {L L' : Matrix (Fin (p + q)) (Fin p) ℂ}
    {T : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hT : T.BlockTriangular id) (hd : IsUnit T.det)
    (e : perMat Q L = perMat Q' L' * T) :
    ∃ U : Matrix (Fin q) (Fin q) ℂ, U.BlockTriangular id ∧ IsUnit U.det ∧ Q = U * Q' := by sorry
