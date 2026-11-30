-- Prove2me | Theorems.hex_b7.hex_2b.Thm_Formalism_MainNotions_Inhab_allOf_instW_eq
-- name    : Formalism.MainNotions.Inhab.allOf_instW_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:11.596821+00:00
-- url     : https://prove2.me/theorems/b72b1ef8-779d-5aee-812f-c00a5e0c7f76
-- title:
--   Inhab: all Of inst W eq
-- statement:
--   The Inhab construction uses the all Of inst W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L154-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L154-L176

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.allOf_instW_eq {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (kapI : KapI) (ep : ℕ → ℕ)
    (hR : D.R = D'.R) (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val)
    (hT2 : D.host.T2 = D'.host.T2) (hu0 : D.host.u0.val = D'.host.u0.val)
    (hcls : D.host.cls = D'.host.cls)
    (hhP : ∀ p, (G.hP D p).val = (G.hP D' p).val)
    (hsc : L.sc = L'.sc) (hSc : L.Sc = L'.Sc) (heta : L.etaSz = L'.etaSz)
    (haT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.aT t = L'.aT t')
    (hbT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.bT t = L'.bT t')
    (hwj : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ c (t : G.HH D) (t' : G.HH D'), t.val = t'.val →
      wj D j (tauOf D (c, t)) = wj D' j (tauOf D' (c, t'))) :
    allOf (instW L kapI ep) = allOf (instW L' kapI ep) := by sorry
