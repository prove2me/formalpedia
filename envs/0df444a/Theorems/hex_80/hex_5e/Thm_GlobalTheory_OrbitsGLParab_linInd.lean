-- Prove2me | Theorems.hex_80.hex_5e.Thm_GlobalTheory_OrbitsGLParab_linInd
-- name    : GlobalTheory.OrbitsGLParab.linInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:35.176727+00:00
-- url     : https://prove2.me/theorems/805e12d5-975e-534d-8b5d-ca3ad1941d1a
-- title:
--   Orbits GLParab: lin Ind
-- statement:
--   The Orbits GLParab construction uses the lin Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L54-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L54-L81

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlParabolicOrbitRepresentatives
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.OrbitsGLParab
variable {k : Type} [Field k]
variable {n m : ℕ}

theorem GlobalTheory.OrbitsGLParab.linInd (X : Matrix (Fin n) (Fin m) k) :
    LinearIndependent k
      (fun j : {j : Fin m // cols X j ∉ Submodule.span k (cols X '' Set.Ioi j)} => cols X j.1) := by sorry
