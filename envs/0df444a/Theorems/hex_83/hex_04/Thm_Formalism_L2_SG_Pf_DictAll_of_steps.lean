-- Prove2me | Theorems.hex_83.hex_04.Thm_Formalism_L2_SG_Pf_DictAll_of_steps
-- name    : Formalism.L2.SG.Pf.DictAll_of_steps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:46.002067+00:00
-- url     : https://prove2.me/theorems/8304c77e-2489-5574-9d5f-c9a8690fbd73
-- title:
--   Pf: Dict All of steps
-- statement:
--   The Pf construction uses the Dict All of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L930-L939
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L930-L939

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict

theorem Formalism.L2.SG.Pf.DictAll_of_steps (k r : ℕ)
    (h : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
      (M : Model F E), M.OK →
      ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V),
        Module.finrank E V = k + 2 * r + 1 → 4 * r + 7 ≤ k →
        ∀ P : FPair H r, P.RelG (theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) →
          ¬ P.PrimeTo → ∀ (R : Reps P) (d0 : Datum P), Steps k R d0) : DictAll k r := by sorry
