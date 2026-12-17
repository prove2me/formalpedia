-- Prove2me | Theorems.hex_81.hex_2b.Thm_GlobalTheory_ShFam_FlagTie_lower_one
-- name    : GlobalTheory.ShFam.FlagTie.lower_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:31:48.399836+00:00
-- url     : https://prove2.me/theorems/812bc2dc-d147-5233-b43a-5e2b73b6eef3
-- title:
--   Flag Tie: lower one
-- statement:
--   The Flag Tie construction uses the lower one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullFlagFamilyLieCompatibleGraded.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullFlagFamilyLieCompatibleGraded.lean#L40-L40

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullFlagFamilyLieCompatibleGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagTie
variable {ι : Type} {m : ι → ℕ} {K : Type} [Field K]

theorem GlobalTheory.ShFam.FlagTie.lower_one : Lower (1 : Mat m K) := by sorry
