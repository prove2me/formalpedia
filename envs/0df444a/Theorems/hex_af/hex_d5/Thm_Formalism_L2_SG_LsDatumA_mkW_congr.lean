-- Prove2me | Theorems.hex_af.hex_d5.Thm_Formalism_L2_SG_LsDatumA_mkW_congr
-- name    : Formalism.L2.SG.LsDatumA.mkW_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:58.904638+00:00
-- url     : https://prove2.me/theorems/afd588b2-5dd0-5ab2-bbae-b6bb0264f6a9
-- title:
--   Ls Datum A: mk W congr
-- statement:
--   The Ls Datum A construction uses the mk W congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACR.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACR.lean#L31-L34

import Mathlib
import Definitions.hex_eb.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGP
import Definitions.hex_c7.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}

theorem Formalism.L2.SG.LsDatumA.mkW_congr {g : Fin (r + 1) → V} {a b : V} (ha : a ∈ H.perp (H.X g)) (hb : b ∈ H.perp (H.X g))
    (h : a = b) : H.mkW g ⟨a, ha⟩ = H.mkW g ⟨b, hb⟩ := by sorry
