-- Prove2me | Theorems.hex_90.hex_4e.Thm_P2M_GlobalTheory_T_isCompact_boundedTorus__739c7e826d95
-- name    : P2M_GlobalTheory_T_isCompact_boundedTorus__739c7e826d95
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:25:50.980356+00:00
-- url     : https://prove2.me/theorems/904eb68f-6875-5c86-8900-1fc375376e11
-- title:
--   P2 M Global Theory T is Compact bounded Torus  739c7e826d95: P2 M Global Theory T is Compact bounded Torus  739c7e826d95
-- statement:
--   The P2 M Global Theory T is Compact bounded Torus  739c7e826d95 construction uses the P2 M Global Theory T is Compact bounded Torus  739c7e826d95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCompactBoundedTorusStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCompactBoundedTorusStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactBoundedTorus
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactBoundedTorusStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isCompact_boundedTorus__739c7e826d95 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ) (R1 R2 : kˣ), IsCompact {t : Fin m → kˣ | ∀ i, valuation k (R2 : k) ≤ valuation k (t i : k) ∧ valuation k (t i : k) ≤ valuation k (R1 : k)} := by sorry

alias «GlobalTheory».«T».«isCompact_boundedTorus'» := P2M_GlobalTheory_T_isCompact_boundedTorus__739c7e826d95
