-- Prove2me | Theorems.hex_5b.hex_9c.Thm_Formalism_L2_SG_CovariantRepresentation_hJ_unitary
-- name    : Formalism.L2.SG.CovariantRepresentation.hJ_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:10:56.616327+00:00
-- url     : https://prove2.me/theorems/5b9c9dd1-808f-58bb-b4e5-037c8afb5ffd
-- title:
--   Covariant Representation: h J unitary
-- statement:
--   The Covariant Representation construction uses the h J unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NinfConjIff.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NinfConjIff.lean#L20-L23

import Mathlib
import Definitions.hex_67.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovariantRepresentation
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.KappaOffDiagonal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.CovariantRepresentation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n r : ℕ}

theorem Formalism.L2.SG.CovariantRepresentation.hJ_unitary (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ) (hU : Pᴴ * Formalism.REAL.Jm ε * P = Formalism.REAL.Jm ε)
    (x y : Fin n → ℂ) : hJ ε (P *ᵥ x) (P *ᵥ y) = hJ ε x y := by sorry
