-- Prove2me | Theorems.hex_4a.hex_ca.Thm_UpperTheory_V_KT_vxdet
-- name    : UpperTheory.V.KT.vxdet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:25:10.301223+00:00
-- url     : https://prove2.me/theorems/4aca16e3-b390-536f-ae86-7bcf74bc3b42
-- title:
--   KT: vxdet
-- statement:
--   The KT construction uses the vxdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/FiniteSubfamilySpansDual.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/FiniteSubfamilySpansDual.lean#L37-L57

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_4b.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rankhs
import Definitions.hex_e7.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_FiniteSubfamilySpansDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.vxdet :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (v : Vx L N),
    ∃ M : Finset (Lat L N), M.card ≤ dd L N * N ∧ (∀ y ∈ M, q v.1 y = 1) ∧
      ∀ h : HS L N, (∀ y ∈ M, q h y = 1) → h = v.1 := by sorry
