-- Prove2me | Theorems.hex_cd.hex_a0.Thm_GlobalTheory_CechInv_iSup_pairOpen
-- name    : GlobalTheory.CechInv.iSup_pairOpen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:07:50.789631+00:00
-- url     : https://prove2.me/theorems/cda08f30-eb51-55ed-9493-d55450ab1368
-- title:
--   Cech Inv: i Sup pair Open
-- statement:
--   The Cech Inv construction uses the i Sup pair Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L33-L40

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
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
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {J : Type}

theorem GlobalTheory.CechInv.iSup_pairOpen (V : J → A.left.Opens) (hV : ⨆ a, V a = ⊤) : ⨆ t, pairOpen V t = ⊤ := by sorry
