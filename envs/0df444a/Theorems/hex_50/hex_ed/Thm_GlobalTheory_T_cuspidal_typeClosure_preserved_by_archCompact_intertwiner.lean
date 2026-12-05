-- Prove2me | Theorems.hex_50.hex_ed.Thm_GlobalTheory_T_cuspidal_typeClosure_preserved_by_archCompact_intertwiner
-- name    : GlobalTheory.T.cuspidal_typeClosure_preserved_by_archCompact_intertwiner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:26:27.170463+00:00
-- url     : https://prove2.me/theorems/50edc0e8-4bb2-507a-a331-bcedf600b7d3
-- title:
--   T: cuspidal type Closure preserved by arch Compact intertwiner
-- statement:
--   The T construction uses the cuspidal type Closure preserved by arch Compact intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTypeClosurePreservedByArchCompactIntertwStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTypeClosurePreservedByArchCompactIntertwStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTypeClosurePreservedByArchCompactIntertw
import Mathlib
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_6a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTypeClosurePreservedByArchCompactIntertwStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.Published GlobalTheory.IdemAdj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_typeClosure_preserved_by_archCompact_intertwiner : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (W : Type) [AddCommGroup W] [Module ℂ W] (ρ₀ : Representation ℂ (Kinf E a) W) (U : Submodule ℂ π.V), FiniteDimensional ℂ U → (∀ k, ∀ u ∈ U, cptOn π k u ∈ U) → ∀ f : π.V →ₗ[ℂ] π.V, (∀ k, ∀ u ∈ U, f (cptOn π k u) = cptOn π k (f u)) → ∀ u ∈ U, (∀ g, (fun k : Kinf E a => (cptRep E a k u.1).1 g) ∈ AutFin.coeffSpan ρ₀) → ∀ g, (fun k : Kinf E a => (cptRep E a k (f u).1).1 g) ∈ AutFin.coeffSpan ρ₀ := by sorry
