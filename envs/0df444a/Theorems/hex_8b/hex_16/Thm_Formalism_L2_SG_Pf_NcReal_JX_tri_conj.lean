-- Prove2me | Theorems.hex_8b.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_tri_conj
-- name    : Formalism.L2.SG.Pf.NcReal.JX.tri_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:52.936408+00:00
-- url     : https://prove2.me/theorems/8b161b75-1a82-578a-a36c-94a34487243c
-- title:
--   JX: tri conj
-- statement:
--   The JX construction uses the tri conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L209-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L209-L234

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {r k : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.tri_conj (F Δ : Matrix (Fin r) (Fin r) ℂ) (hF : ∀ d a, d < a → F d a = 0) (hF1 : ∀ a, F a a = 1)
    (b a : Fin r) (hΔ : ∀ c d : Fin r, b ≤ c → a ≤ d → (c, d) ≠ (b, a) → Δ c d = 0) :
    (Fᴴ * Δ * F) b a = Δ b a := by sorry
