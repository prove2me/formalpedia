-- Prove2me | Theorems.hex_54.hex_30.Thm_GlobalTheory_IwEq_iwahori_eq_glnLocal_iwahori
-- name    : GlobalTheory.IwEq.iwahori_eq_glnLocal_iwahori
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:03:17.044234+00:00
-- url     : https://prove2.me/theorems/54305278-4e14-583a-93bf-c8253c236904
-- title:
--   Iw Eq: iwahori eq gln Local iwahori
-- statement:
--   The Iw Eq construction uses the iwahori eq gln Local iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IwahoriSubgroupDefinitionsAgree.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IwahoriSubgroupDefinitionsAgree.lean#L8-L32

import Mathlib
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IwahoriAdmissibleSet
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IwahoriSubgroupDefinitionsAgree
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IwFn GlobalTheory.SmGL GlobalTheory.TfJl ValuativeRel Matrix
open GlobalTheory GlobalTheory.IwEq

theorem GlobalTheory.IwEq.iwahori_eq_glnLocal_iwahori : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a : ℕ),
    iwahori k (Fin a) = GroundTheory.Automorphic.GLnLocal.iwahori k a := by sorry
