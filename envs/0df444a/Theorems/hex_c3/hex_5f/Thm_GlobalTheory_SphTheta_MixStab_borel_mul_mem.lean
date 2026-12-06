-- Prove2me | Theorems.hex_c3.hex_5f.Thm_GlobalTheory_SphTheta_MixStab_borel_mul_mem
-- name    : GlobalTheory.SphTheta.MixStab.borel_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:02:38.73685+00:00
-- url     : https://prove2.me/theorems/c35fad08-f9ab-5105-bf0d-91e3b74c505d
-- title:
--   Mix Stab: borel mul mem
-- statement:
--   The Mix Stab construction uses the borel mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryBorelPreservesMixedModelLatticeLowerBlock.lean#L103-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryBorelPreservesMixedModelLatticeLowerBlock.lean#L103-L132

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_01.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlock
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
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.MixStab
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SphTheta.MixStab.borel_mul_mem {σ : L →+* L} {n' n : ℕ} (hv : ∀ x, Valued.v (σ x) = Valued.v x) {g : GU σ n} {h : GU σ n'}
    (hg : IsBorelU g) (hh : IsBorelU h) (a : Matrix (Fin n') (Fin n) L) (ha : a ∈ mixLat L n' n) :
    (h.1.1 * a * g.1.1 : Matrix (Fin n') (Fin n) L) ∈ mixLat L n' n := by sorry
