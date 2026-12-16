-- Prove2me | Theorems.hex_61.hex_c2.Thm_GlobalTheory_T_gram_invariant_under_group_action
-- name    : GlobalTheory.T.gram_invariant_under_group_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:18.634073+00:00
-- url     : https://prove2.me/theorems/61c23886-fbb5-5a69-a04a-6149b8c2d686
-- title:
--   T: gram invariant under group action
-- statement:
--   The T construction uses the gram invariant under group action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupActionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupActionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_invariant_under_group_action : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (g₀ : GL (Fin N) D.host.E), g₀ ∈ (s.fd k).Γ → ∀ (f f' : (s.fd k).dom), f'.1 = ReciprocityTheory.ChartRestriction.G.FD.lact g₀ f.1 → ∀ t, x.gramW L k f' t = x.gramW L k f t ∧ x.gramOm L k f' t = x.gramOm L k f t := by sorry
