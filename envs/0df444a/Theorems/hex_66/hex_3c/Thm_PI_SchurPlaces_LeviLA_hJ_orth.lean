-- Prove2me | Theorems.hex_66.hex_3c.Thm_PI_SchurPlaces_LeviLA_hJ_orth
-- name    : PI.SchurPlaces.LeviLA.hJ_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:51:23.285227+00:00
-- url     : https://prove2.me/theorems/663c0971-b377-58fc-96d2-b2e642e23e02
-- title:
--   Levi LA: h J orth
-- statement:
--   The Levi LA construction uses the h J orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L359-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L359-L364

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}

theorem PI.SchurPlaces.LeviLA.hJ_orth (q : Fin k → Fin n → ℂ) (hq : ∀ a b, hJ ε (q a) (q b) = if a = b then 1 else 0)
    (p p' : Fin n → ℂ) (hp : ∀ b, hJ ε p (q b) = 0) (hp' : ∀ b, hJ ε (q b) p' = 0) (c d : Fin k → ℂ) :
    hJ ε (p + ∑ b, c b • q b) (p' + ∑ b, d b • q b) = hJ ε p p' + ∑ b, conj (c b) * d b := by sorry
