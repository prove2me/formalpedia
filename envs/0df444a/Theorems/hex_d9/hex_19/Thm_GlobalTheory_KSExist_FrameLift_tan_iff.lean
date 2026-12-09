-- Prove2me | Theorems.hex_d9.hex_19.Thm_GlobalTheory_KSExist_FrameLift_tan_iff
-- name    : GlobalTheory.KSExist.FrameLift.tan_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:12:31.205687+00:00
-- url     : https://prove2.me/theorems/d919d23d-eb4b-5558-b8af-8a889aff074b
-- title:
--   Frame Lift: tan iff
-- statement:
--   The Frame Lift construction uses the tan iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameTangentVectorsOfIsGrpPullback.lean#L36-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameTangentVectorsOfIsGrpPullback.lean#L36-L51

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameTangentVectorsOfIsGrpPullback
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_tan_iff
import Theorems.hex_b5.hex_b1.Thm_GlobalTheory_DepthExt_tan_iff
import Theorems.hex_f6.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSExist GlobalTheory.KSExist.FrameLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [CommRing K] {x : Sp K ⟶ Xo.X} {A : Over (Sp K)} [GrpObj A]
  {π : A.left ⟶ Xo.univ.t.G.left}

theorem GlobalTheory.KSExist.FrameLift.tan_iff (hπ : IsGrpPullback A Xo.univ.t.G x π) (w : epsR K ⟶ A) : IsTanAt x (w.left ≫ π) ↔ IsTangent w := by sorry
