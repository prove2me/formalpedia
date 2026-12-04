-- Prove2me | Theorems.hex_75.hex_c6.Thm_Formalism_L2_SG_Pf_TupOrb_n0rel_pull
-- name    : Formalism.L2.SG.Pf.TupOrb.n0rel_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:00:04.259334+00:00
-- url     : https://prove2.me/theorems/75c6f81a-955f-5579-8604-b70203f283e1
-- title:
--   Tup Orb: n0rel pull
-- statement:
--   The Tup Orb construction uses the n0rel pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L251-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L251-L267

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.TupOrb.n0rel_pull {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ NLam Λ (lf D F0))
    {β : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E} (h0 : ∀ a c, a < c → β a c = 0)
    (h1 : ∀ a, β a a = 1) {a b a' b' : LFlag (VS D) D.R.rS T'}
    (ha : ∀ c, frame a' c = n (rAct β (frame a) c)) (hb : ∀ c, frame b' c = n (rAct β (frame b) c))
    (h : CntLocal.NilradicalFlagMoved F0 Λ a' b') : CntLocal.NilradicalFlagMoved F0 Λ a b := by sorry
