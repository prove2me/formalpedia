-- Prove2me | Theorems.hex_b4.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_weight_one_based_eq
-- name    : Formalism.MainNotions.BridgeLemma.weight_one_based_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:44.849084+00:00
-- url     : https://prove2.me/theorems/b4e46425-3d98-491d-9572-744f3a33c6c4
-- title:
--   Bridge Lemma: weight one based eq
-- statement:
--   The Bridge Lemma construction uses the weight one based eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L262-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L262-L294

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.weight_one_based_eq (lam : Fin n → ℝ) (X km : Matrix (Fin n) (Fin n) ℂ) (hkm : km ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∏ i ∈ Ico 1 n, (Formalism.NuclearRankWeightBounds.D.lead (km.conjTranspose * NormedSpace.exp X * km) i).re
      ^ (-(oneBasedParam lam i - oneBasedParam lam (i + 1) + 1)) = wtF lam X km := by sorry
