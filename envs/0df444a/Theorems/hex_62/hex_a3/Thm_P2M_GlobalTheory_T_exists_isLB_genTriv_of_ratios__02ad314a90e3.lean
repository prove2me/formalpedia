-- Prove2me | Theorems.hex_62.hex_a3.Thm_P2M_GlobalTheory_T_exists_isLB_genTriv_of_ratios__02ad314a90e3
-- name    : P2M_GlobalTheory_T_exists_isLB_genTriv_of_ratios__02ad314a90e3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:09.334921+00:00
-- url     : https://prove2.me/theorems/62a3277c-734b-57bb-afb0-654299aacc2e
-- title:
--   P2 M Global Theory T exists is LB gen Triv of ratios  02ad314a90e3: P2 M Global Theory T exists is LB gen Triv of ratios  02ad314a90e3
-- statement:
--   The P2 M Global Theory T exists is LB gen Triv of ratios  02ad314a90e3 construction uses the P2 M Global Theory T exists is LB gen Triv of ratios  02ad314a90e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsLBGenTrivOfRatiosStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsLBGenTrivOfRatiosStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_d1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatiosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_isLB_genTriv_of_ratios__02ad314a90e3 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (ι : Type) (U : ι → M.Z.Opens) (d : ι → Ω), ⨆ k, U k = ⊤ → (∀ k, d k ≠ 0) → (∀ k k', ∀ z ∈ U k ⊓ U k', d k' / d k ∈ M.O z) → ∃ g : ∀ k k', Γ(M.Z, U k ⊓ U k')ˣ, (⟨ι, U, g⟩ : LB M.Z).IsLB ∧ M.GenTriv ⟨ι, U, g⟩ d := by sorry

alias «GlobalTheory».«T».«exists_isLB_genTriv_of_ratios'» := P2M_GlobalTheory_T_exists_isLB_genTriv_of_ratios__02ad314a90e3
