-- Prove2me | Theorems.hex_8c.hex_e9.Thm_GlobalTheory_SphTheta_isBorelU_inv_mixeq
-- name    : GlobalTheory.SphTheta.isBorelU_inv_mixeq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:03:34.08471+00:00
-- url     : https://prove2.me/theorems/8ce962d4-57aa-5495-ae9b-9fb39ac63832
-- title:
--   Sph Theta: is Borel U inv mixeq
-- statement:
--   The Sph Theta construction uses the is Borel U inv mixeq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelInvariantFormUpperTriangularPairAction.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelInvariantFormUpperTriangularPairAction.lean#L13-L16

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_be.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlockStatement
import Definitions.hex_d6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelInvariantFormUpperTriangularPairAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta

theorem GlobalTheory.SphTheta.isBorelU_inv_mixeq {L : Type} [Field L] {σ : L →+* L} {n : ℕ} {g : GU σ n} (hg : IsBorelU g) :
    IsBorelU g⁻¹ := by sorry
