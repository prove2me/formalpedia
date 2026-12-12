-- Prove2me | Theorems.hex_76.hex_62.Thm_GlobalTheory_CocInv_iSup_idx
-- name    : GlobalTheory.CocInv.iSup_idx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:47.907625+00:00
-- url     : https://prove2.me/theorems/76629ccf-9779-5862-a063-6067294dbb12
-- title:
--   Coc Inv: i Sup idx
-- statement:
--   The Coc Inv construction uses the i Sup idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundarySndTr.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundarySndTr.lean#L48-L55

import Mathlib
import Definitions.hex_12.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobouStatement
import Definitions.hex_57.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfNaturalOnAlgebraPointsOfCoverStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CocInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
omit [GrpObj A]

theorem GlobalTheory.CocInv.iSup_idx {I : Type} (U : I → A.left.Opens) (hU : ⨆ i, U i = ⊤) : ⨆ a : Idx U, a.1.2.1 = ⊤ := by sorry
