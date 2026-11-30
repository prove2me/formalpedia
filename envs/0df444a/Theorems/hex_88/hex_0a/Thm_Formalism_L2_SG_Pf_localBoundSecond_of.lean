-- Prove2me | Theorems.hex_88.hex_0a.Thm_Formalism_L2_SG_Pf_localBoundSecond_of
-- name    : Formalism.L2.SG.Pf.localBoundSecond_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:38:01.091222+00:00
-- url     : https://prove2.me/theorems/880aef9d-3920-5c8d-9337-72895520c06d
-- title:
--   Pf: local Bound Second of
-- statement:
--   The Pf construction uses the local Bound Second of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L468-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L468-L517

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}

theorem Formalism.L2.SG.Pf.localBoundSecond_of (hOK : M.OK) {k : ℕ} (hk : 4 * r + 7 ≤ k) (hG : P.Gv ≠ 0)
    (hex : ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t)
    (hHp : StepHp P) {R : Reps P} {d0 : Datum P} (hS : Steps k R d0) (S : Term V M r → Prop) :
    Nonempty (NGCore2 k R d0 22 S) := by sorry
