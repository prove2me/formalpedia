-- Prove2me | Theorems.hex_68.hex_75.Thm_GlobalTheory_InducedPBW_Onto_symProd_mem_UgF
-- name    : GlobalTheory.InducedPBW.Onto.symProd_mem_UgF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:10.430538+00:00
-- url     : https://prove2.me/theorems/68755128-e7f2-5db3-9c4e-fde3e2170507
-- title:
--   Onto: sym Prod mem Ug F
-- statement:
--   The Onto construction uses the sym Prod mem Ug F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdPLinIsHomogeneous.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdPLinIsHomogeneous.lean#L47-L53

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Onto

theorem GlobalTheory.InducedPBW.Onto.symProd_mem_UgF {p q k m : ℕ} (x : Fin m → Mat p q) (h : m ≤ k) :
    symProd (fun i => ugι p q (x i)) ∈ UgF p q k := by sorry
