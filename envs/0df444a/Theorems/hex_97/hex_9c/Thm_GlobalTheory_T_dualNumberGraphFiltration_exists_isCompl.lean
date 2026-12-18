-- Prove2me | Theorems.hex_97.hex_9c.Thm_GlobalTheory_T_dualNumberGraphFiltration_exists_isCompl
-- name    : GlobalTheory.T.dualNumberGraphFiltration_exists_isCompl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:37:42.589595+00:00
-- url     : https://prove2.me/theorems/979caf07-fab3-5176-bca2-10239241eaa9
-- title:
--   T: dual Number Graph Filtration exists is Compl
-- statement:
--   The T construction uses the dual Number Graph Filtration exists is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationExistsIsComplStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationExistsIsComplStatement.lean#L10-L11

import Mathlib
import Definitions.hex_25.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationExistsIsCompl
import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationExistsIsComplStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualNumberGraphFiltration_exists_isCompl : ∀ (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀], IsAbelianScheme A₀ → ∀ f : HdR A₀ →ₗ[k] HdR A₀, ∃ M : Submodule (DualNumber k) (Crys (epsDP k) (GlobalTheory.DeRham.epsRed k) A₀), IsCompl (GlobalTheory.HTRealise.graphFil A₀ f) M := by sorry
