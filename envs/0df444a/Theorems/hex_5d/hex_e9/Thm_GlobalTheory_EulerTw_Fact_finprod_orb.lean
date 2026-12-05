-- Prove2me | Theorems.hex_5d.hex_e9.Thm_GlobalTheory_EulerTw_Fact_finprod_orb
-- name    : GlobalTheory.EulerTw.Fact.finprod_orb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:27:19.109938+00:00
-- url     : https://prove2.me/theorems/5de98f4f-469a-524d-b6e0-4c108a4bae33
-- title:
--   Fact: finprod orb
-- statement:
--   The Fact construction uses the finprod orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemKGL.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemKGL.lean#L55-L73

import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.Fact
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.EulerTw.Fact.finprod_orb (S : Set (Pl E)) (φ : ∀ w : Pl E, GLw n w → ℂ) (x : GL (Fin n) (FiniteAdeleRing (𝓞 E) E))
    (u : Pl E) :
    FU E n S φ u (pfU E n u x) = ∏ w ∈ orb E u, (if w ∈ S then φ w (GeneralLinearGroup.map (pLoc E w) x) else
      (GlobalTheory.LFun.KGL w n : Set (GLw n w)).indicator 1 (GeneralLinearGroup.map (pLoc E w) x)) := by sorry
